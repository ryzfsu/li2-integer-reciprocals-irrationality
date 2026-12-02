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

def q11EdgeS005G000082P08U : Rat := ((155413568475526759711 : Rat) / 459594294761086445000)
def q11EdgeS005G000082P08LogArgument : Rat := ((265208749502738940733612266897243132803521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082P08AtanArgument : Rat := ((155413568475526759711 : Rat) / 490973901787500000000)
theorem q11EdgeS005G000082P08U_exact : q11EdgeS005G000082X - pinnedEdge 8 = q11EdgeS005G000082P08U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (40 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (155413568475526759711 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 8) = N3.frac (155413568475526759711) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P08U = N3.frac (155413568475526759711) (459594294761086445000) := by simp only [q11EdgeS005G000082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (155413568475526759711 : Int) * 459594294761086445000 = (155413568475526759711 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 8) = q11EdgeS005G000082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P08LogArgument_exact : q11EdgeS005G000082P08U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P08LogArgument := by
  have hBridge1 : q11EdgeS005G000082P08U = N3.frac (155413568475526759711) (459594294761086445000) := by simp only [q11EdgeS005G000082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (155413568475526759711 : Int) * (155413568475526759711 : Int) * (211226915776940411304742236762738025000000 : Int) = (24153377266297245038456016897243132803521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P08U * q11EdgeS005G000082P08U) = N3.frac (24153377266297245038456016897243132803521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08U ^ 2) = (q11EdgeS005G000082P08U * q11EdgeS005G000082P08U) := pow_two q11EdgeS005G000082P08U
  have hBridge8 : (q11EdgeS005G000082P08U ^ 2) = N3.frac (24153377266297245038456016897243132803521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((24153377266297245038456016897243132803521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (265208749502738940733612266897243132803521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P08U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P08LogArgument = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (265208749502738940733612266897243132803521 : Int) * 211226915776940411304742236762738025000000 = (265208749502738940733612266897243132803521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P08U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P08AtanArgument_exact : q11EdgeS005G000082P08U / q11EdgeS005G000082Y = q11EdgeS005G000082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P08U = N3.frac (155413568475526759711) (459594294761086445000) := by simp only [q11EdgeS005G000082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (155413568475526759711 : Int) * 91918858952217289 * (490973901787500000000 : Int) = (155413568475526759711 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P08U / q11EdgeS005G000082Y) = N3.frac (155413568475526759711) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P08AtanArgument = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (155413568475526759711 : Int) * 490973901787500000000 = (155413568475526759711 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P08U / q11EdgeS005G000082Y) = q11EdgeS005G000082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P08LogK : Int := 0
def q11EdgeS005G000082P08LogDown : Rat := ((1380506375305 : Rat) / 1099511627776)
def q11EdgeS005G000082P08LogUp : Rat := ((690253187653 : Rat) / 549755813888)
def q11EdgeS005G000082P08LogY : Rat := ((280994747529 : Rat) / 2480018003081)
theorem q11EdgeS005G000082P08LogK_exact : logRed q11EdgeS005G000082P08LogArgument = q11EdgeS005G000082P08LogK := by
  have hBridge1 : q11EdgeS005G000082P08LogArgument = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (84253624190740259541215789827544910338881 : Int) * 265208749502738940733612266897243132803521 + (-105785752873920982311538165323695008157268 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P08LogArgument.num = (265208749502738940733612266897243132803521 : Int) ∧ q11EdgeS005G000082P08LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (84253624190740259541215789827544910338881) (-105785752873920982311538165323695008157268) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 265208749502738940733612266897243132803521 := by decide +kernel
  have hInt6 : (265208749502738940733612266897243132803521 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 265208749502738940733612266897243132803521 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (265208749502738940733612266897243132803521 : Int) * 1 * (211226915776940411304742236762738025000000 : Int) = (265208749502738940733612266897243132803521 : Int) * 211226915776940411304742236762738025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P08LogArgument / pow2z (0 : Int)) = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (265208749502738940733612266897243132803521 : Int) * 3 ≤ (4 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 211226915776940411304742236762738025000000 ≤ (265208749502738940733612266897243132803521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 137 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 265208749502738940733612266897243132803521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G000082P08LogDown_exact : rdn (q11EdgeS005G000082P08LogArgument / pow2z q11EdgeS005G000082P08LogK) = q11EdgeS005G000082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogArgument = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (265208749502738940733612266897243132803521 : Int) * 1 * (211226915776940411304742236762738025000000 : Int) = (265208749502738940733612266897243132803521 : Int) * 211226915776940411304742236762738025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P08LogArgument / pow2z q11EdgeS005G000082P08LogK) = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (211226915776940411304742236762738025000000 : Nat) := by decide +kernel
  have hInt17 : (1380506375305 : Int) * 211226915776940411304742236762738025000000 ≤ (265208749502738940733612266897243132803521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (265208749502738940733612266897243132803521 : Int) * 1099511627776 < ((1380506375305 : Int)+1) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P08LogArgument / pow2z q11EdgeS005G000082P08LogK)) = N3.frac (1380506375305) 1099511627776 := root129_rdn_cert (1380506375305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P08LogDown = N3.frac (1380506375305) (1099511627776) := by simp only [q11EdgeS005G000082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1380506375305 : Int) * 1099511627776 = (1380506375305 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P08LogArgument / pow2z q11EdgeS005G000082P08LogK)) = q11EdgeS005G000082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P08LogUp_exact : rup (q11EdgeS005G000082P08LogArgument / pow2z q11EdgeS005G000082P08LogK) = q11EdgeS005G000082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogArgument = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (265208749502738940733612266897243132803521 : Int) * 1 * (211226915776940411304742236762738025000000 : Int) = (265208749502738940733612266897243132803521 : Int) * 211226915776940411304742236762738025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P08LogArgument / pow2z q11EdgeS005G000082P08LogK) = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (211226915776940411304742236762738025000000 : Nat) := by decide +kernel
  have hInt17 : ((1380506375306 : Int)-1) * 211226915776940411304742236762738025000000 < (265208749502738940733612266897243132803521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (265208749502738940733612266897243132803521 : Int) * 1099511627776 ≤ (1380506375306 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P08LogArgument / pow2z q11EdgeS005G000082P08LogK)) = N3.frac (1380506375306) 1099511627776 := root129_rup_cert (1380506375306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P08LogUp = N3.frac (690253187653) (549755813888) := by simp only [q11EdgeS005G000082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1380506375306 : Int) * 549755813888 = (690253187653 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P08LogArgument / pow2z q11EdgeS005G000082P08LogK)) = q11EdgeS005G000082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P08LogY_exact : logCoordinate q11EdgeS005G000082P08LogDown = q11EdgeS005G000082P08LogY := by
  have hBridge1 : q11EdgeS005G000082P08LogDown = N3.frac (1380506375305) (1099511627776) := by simp only [q11EdgeS005G000082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1380506375305 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (280994747529 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P08LogDown - (1 : Rat)) = N3.frac (280994747529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1380506375305 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2480018003081 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P08LogDown + (1 : Rat)) = N3.frac (2480018003081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (280994747529 : Int) * 1099511627776 * (2480018003081 : Int) = (280994747529 : Int) * 1099511627776 * (2480018003081 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P08LogDown - (1 : Rat)) / (q11EdgeS005G000082P08LogDown + (1 : Rat))) = N3.frac (280994747529) (2480018003081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P08LogDown = ((q11EdgeS005G000082P08LogDown - (1 : Rat)) / (q11EdgeS005G000082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P08LogDown = N3.frac (280994747529) (2480018003081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (280994747529 : Int) * 2480018003081 = (280994747529 : Int) * 2480018003081 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P08LogDown = q11EdgeS005G000082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P08LogH0 : Rat := ((3403125226916267567612265195043766198067405289527415580305813378812100915600566955509351093469389475137773709264382149585987532 : Rat) / 3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385)
def q11EdgeS005G000082P08LogH1 : Rat := ((555216709291905274719101776184190491742174754913685735606296924413143133959770589456184491140359557601 : Rat) / 1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355)
def q11EdgeS005G000082P08LogH2 : Rat := ((18081055338206868174013913173338479553135190694953510533377086664195904912992 : Rat) / 89575600948061807694906271953489786994085246091716165824093192116268825475185)
def q11EdgeS005G000082P08LogH3 : Rat := ((420312184775966841230663877595359569584138609497751 : Rat) / 2912795930302904977727900938559217585001775908081517)
def q11EdgeS005G000082P08LogH4 : Rat := ((68366004684914558244870740 : Rat) / 608898440264981221623763539)
def q11EdgeS005G000082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P08LogP1 : Rat := ((78958048138886451605841 : Rat) / 6150489295605870925492561)
def q11EdgeS005G000082P08LogP2 : Rat := ((6234373365902710244176787956397614087625317281 : Rat) / 37828518575362402308154557643626202402620466338721)
def q11EdgeS005G000082P08LogP3 : Rat := ((492253952340737753565993375413986093102112765678197739368069577838321 : Rat) / 232663898566394305701055251827246199984637002835626404737904395107191754481)
def q11EdgeS005G000082P08LogP4 : Rat := ((38867411265477088631031712158177849369423265442324660916432119562597048760931296595917232961 : Rat) / 1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841)
def q11EdgeS005G000082P08LogP5 : Rat := ((3068894929733437540796259188371938046463447576466223502159549188470356343452882034725723341568523364660603745325201 : Rat) / 8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801)
def q11EdgeS005G000082P08LogP6 : Rat := ((242313953595077315693026880411908212028352530195728398789648235243207378061878496575788359436839841234573392639872833642517841423216099041 : Rat) / 54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361)
theorem q11EdgeS005G000082P08LogH6_exact : hsum (q11EdgeS005G000082P08LogY ^ 2) 6 0 = q11EdgeS005G000082P08LogH6 := by
  have hBridge1 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge8 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P08LogH5_exact : hsum (q11EdgeS005G000082P08LogY ^ 2) 5 1 = q11EdgeS005G000082P08LogH5 := by
  have hBridge1 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge8 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78958048138886451605841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6150489295605870925492561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH6)) = q11EdgeS005G000082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 5 0 q11EdgeS005G000082P08LogH6 q11EdgeS005G000082P08LogH5 q11EdgeS005G000082P08LogH6_exact hBridge32
theorem q11EdgeS005G000082P08LogH4_exact : hsum (q11EdgeS005G000082P08LogY ^ 2) 4 2 = q11EdgeS005G000082P08LogH4 := by
  have hBridge1 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge8 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogH4 = N3.frac (68366004684914558244870740) (608898440264981221623763539) := by simp only [q11EdgeS005G000082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67655382251664580180418171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78958048138886451605841 : Int) * (1 : Int) * (67655382251664580180418171 : Int) = (78958048138886451605841 : Int) * 6150489295605870925492561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH5) = N3.frac (78958048138886451605841) (67655382251664580180418171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67655382251664580180418171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (608898440264981221623763539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67655382251664580180418171 + (78958048138886451605841 : Int) * 9) * (608898440264981221623763539 : Int) = (68366004684914558244870740 : Int) * 9 * 67655382251664580180418171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH5)) = N3.frac (68366004684914558244870740) (608898440264981221623763539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (608898440264981221623763539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (608898440264981221623763539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68366004684914558244870740 : Int) * 608898440264981221623763539 = (68366004684914558244870740 : Int) * 608898440264981221623763539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH5)) = q11EdgeS005G000082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 4 1 q11EdgeS005G000082P08LogH5 q11EdgeS005G000082P08LogH4 q11EdgeS005G000082P08LogH5_exact hBridge32
theorem q11EdgeS005G000082P08LogH3_exact : hsum (q11EdgeS005G000082P08LogY ^ 2) 3 3 = q11EdgeS005G000082P08LogH3 := by
  have hBridge1 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge8 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogH3 = N3.frac (420312184775966841230663877595359569584138609497751) (2912795930302904977727900938559217585001775908081517) := by simp only [q11EdgeS005G000082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P08LogH4 = N3.frac (68366004684914558244870740) (608898440264981221623763539) := by simp only [q11EdgeS005G000082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (608898440264981221623763539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (416113704328986425389700134079888226428825129725931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78958048138886451605841 : Int) * (68366004684914558244870740 : Int) * (416113704328986425389700134079888226428825129725931 : Int) = (599782920997202262994820502210191879330497110260 : Int) * 6150489295605870925492561 * 608898440264981221623763539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH4) = N3.frac (599782920997202262994820502210191879330497110260) (416113704328986425389700134079888226428825129725931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (416113704328986425389700134079888226428825129725931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2912795930302904977727900938559217585001775908081517 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 416113704328986425389700134079888226428825129725931 + (599782920997202262994820502210191879330497110260 : Int) * 7) * (2912795930302904977727900938559217585001775908081517 : Int) = (420312184775966841230663877595359569584138609497751 : Int) * 7 * 416113704328986425389700134079888226428825129725931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH4)) = N3.frac (420312184775966841230663877595359569584138609497751) (2912795930302904977727900938559217585001775908081517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2912795930302904977727900938559217585001775908081517 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2912795930302904977727900938559217585001775908081517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (420312184775966841230663877595359569584138609497751 : Int) * 2912795930302904977727900938559217585001775908081517 = (420312184775966841230663877595359569584138609497751 : Int) * 2912795930302904977727900938559217585001775908081517 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH4)) = q11EdgeS005G000082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 3 2 q11EdgeS005G000082P08LogH4 q11EdgeS005G000082P08LogH3 q11EdgeS005G000082P08LogH4_exact hBridge32
theorem q11EdgeS005G000082P08LogH2_exact : hsum (q11EdgeS005G000082P08LogY ^ 2) 2 4 = q11EdgeS005G000082P08LogH2 := by
  have hBridge1 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge8 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogH2 = N3.frac (18081055338206868174013913173338479553135190694953510533377086664195904912992) (89575600948061807694906271953489786994085246091716165824093192116268825475185) := by simp only [q11EdgeS005G000082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P08LogH3 = N3.frac (420312184775966841230663877595359569584138609497751) (2912795930302904977727900938559217585001775908081517) := by simp only [q11EdgeS005G000082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2912795930302904977727900938559217585001775908081517 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17915120189612361538981254390697957398817049218343233164818638423253765095037 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78958048138886451605841 : Int) * (420312184775966841230663877595359569584138609497751 : Int) * (17915120189612361538981254390697957398817049218343233164818638423253765095037 : Int) = (33187029718901327006531756528104430863628295322055473711689648188427963591 : Int) * 6150489295605870925492561 * 2912795930302904977727900938559217585001775908081517 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH3) = N3.frac (33187029718901327006531756528104430863628295322055473711689648188427963591) (17915120189612361538981254390697957398817049218343233164818638423253765095037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17915120189612361538981254390697957398817049218343233164818638423253765095037 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89575600948061807694906271953489786994085246091716165824093192116268825475185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17915120189612361538981254390697957398817049218343233164818638423253765095037 + (33187029718901327006531756528104430863628295322055473711689648188427963591 : Int) * 5) * (89575600948061807694906271953489786994085246091716165824093192116268825475185 : Int) = (18081055338206868174013913173338479553135190694953510533377086664195904912992 : Int) * 5 * 17915120189612361538981254390697957398817049218343233164818638423253765095037 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH3)) = N3.frac (18081055338206868174013913173338479553135190694953510533377086664195904912992) (89575600948061807694906271953489786994085246091716165824093192116268825475185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89575600948061807694906271953489786994085246091716165824093192116268825475185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89575600948061807694906271953489786994085246091716165824093192116268825475185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18081055338206868174013913173338479553135190694953510533377086664195904912992 : Int) * 89575600948061807694906271953489786994085246091716165824093192116268825475185 = (18081055338206868174013913173338479553135190694953510533377086664195904912992 : Int) * 89575600948061807694906271953489786994085246091716165824093192116268825475185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH3)) = q11EdgeS005G000082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 2 3 q11EdgeS005G000082P08LogH3 q11EdgeS005G000082P08LogH2 q11EdgeS005G000082P08LogH3_exact hBridge32
theorem q11EdgeS005G000082P08LogH1_exact : hsum (q11EdgeS005G000082P08LogY ^ 2) 1 5 = q11EdgeS005G000082P08LogH1 := by
  have hBridge1 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge8 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogH1 = N3.frac (555216709291905274719101776184190491742174754913685735606296924413143133959770589456184491140359557601) (1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355) := by simp only [q11EdgeS005G000082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P08LogH2 = N3.frac (18081055338206868174013913173338479553135190694953510533377086664195904912992) (89575600948061807694906271953489786994085246091716165824093192116268825475185) := by simp only [q11EdgeS005G000082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89575600948061807694906271953489786994085246091716165824093192116268825475185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (550933774778517251473824183642160925635724676848383146629564362318968342375516298285870389441007598785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78958048138886451605841 : Int) * (18081055338206868174013913173338479553135190694953510533377086664195904912992 : Int) * (550933774778517251473824183642160925635724676848383146629564362318968342375516298285870389441007598785 : Int) = (1427644837796007748425864180676522035483359355100862992244187364724930528084763723438033899783986272 : Int) * 6150489295605870925492561 * 89575600948061807694906271953489786994085246091716165824093192116268825475185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH2) = N3.frac (1427644837796007748425864180676522035483359355100862992244187364724930528084763723438033899783986272) (550933774778517251473824183642160925635724676848383146629564362318968342375516298285870389441007598785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (550933774778517251473824183642160925635724676848383146629564362318968342375516298285870389441007598785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 550933774778517251473824183642160925635724676848383146629564362318968342375516298285870389441007598785 + (1427644837796007748425864180676522035483359355100862992244187364724930528084763723438033899783986272 : Int) * 3) * (1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355 : Int) = (555216709291905274719101776184190491742174754913685735606296924413143133959770589456184491140359557601 : Int) * 3 * 550933774778517251473824183642160925635724676848383146629564362318968342375516298285870389441007598785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH2)) = N3.frac (555216709291905274719101776184190491742174754913685735606296924413143133959770589456184491140359557601) (1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (555216709291905274719101776184190491742174754913685735606296924413143133959770589456184491140359557601 : Int) * 1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355 = (555216709291905274719101776184190491742174754913685735606296924413143133959770589456184491140359557601 : Int) * 1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH2)) = q11EdgeS005G000082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 1 4 q11EdgeS005G000082P08LogH2 q11EdgeS005G000082P08LogH1 q11EdgeS005G000082P08LogH2_exact hBridge32
theorem q11EdgeS005G000082P08LogH0_exact : hsum (q11EdgeS005G000082P08LogY ^ 2) 0 6 = q11EdgeS005G000082P08LogH0 := by
  have hBridge1 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge8 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P08LogH0 = N3.frac (3403125226916267567612265195043766198067405289527415580305813378812100915600566955509351093469389475137773709264382149585987532) (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385) := by simp only [q11EdgeS005G000082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P08LogH1 = N3.frac (555216709291905274719101776184190491742174754913685735606296924413143133959770589456184491140359557601) (1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355) := by simp only [q11EdgeS005G000082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78958048138886451605841 : Int) * (555216709291905274719101776184190491742174754913685735606296924413143133959770589456184491140359557601 : Int) * (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 : Int) = (14612942553261460439516172522956606943745372271361548202748273499803506743825746295114290771128314116256090988033179595849147 : Int) * 6150489295605870925492561 * 1652801324335551754421472550926482776907174030545149439888693086956905027126548894857611168323022796355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH1) = N3.frac (14612942553261460439516172522956606943745372271361548202748273499803506743825746295114290771128314116256090988033179595849147) (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 + (14612942553261460439516172522956606943745372271361548202748273499803506743825746295114290771128314116256090988033179595849147 : Int) * 1) * (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 : Int) = (3403125226916267567612265195043766198067405289527415580305813378812100915600566955509351093469389475137773709264382149585987532 : Int) * 1 * 3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH1)) = N3.frac (3403125226916267567612265195043766198067405289527415580305813378812100915600566955509351093469389475137773709264382149585987532) (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3403125226916267567612265195043766198067405289527415580305813378812100915600566955509351093469389475137773709264382149585987532 : Int) * 3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 = (3403125226916267567612265195043766198067405289527415580305813378812100915600566955509351093469389475137773709264382149585987532 : Int) * 3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P08LogY ^ 2) * q11EdgeS005G000082P08LogH1)) = q11EdgeS005G000082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 0 5 q11EdgeS005G000082P08LogH1 q11EdgeS005G000082P08LogH0 q11EdgeS005G000082P08LogH1_exact hBridge32
theorem q11EdgeS005G000082P08LogP0_exact : (q11EdgeS005G000082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P08LogP0 := by
  have hBridge1 : q11EdgeS005G000082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P08LogP1_exact : (q11EdgeS005G000082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P08LogP1 := by
  have hBridge1 : q11EdgeS005G000082P08LogP1 = N3.frac (78958048138886451605841) (6150489295605870925492561) := by simp only [q11EdgeS005G000082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge10 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (78958048138886451605841 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 1 * 6150489295605870925492561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P08LogP0 * (q11EdgeS005G000082P08LogY ^ 2)) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78958048138886451605841 : Int) * 6150489295605870925492561 = (78958048138886451605841 : Int) * 6150489295605870925492561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P08LogP0 * (q11EdgeS005G000082P08LogY ^ 2)) = q11EdgeS005G000082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 0 q11EdgeS005G000082P08LogP0 q11EdgeS005G000082P08LogP1 q11EdgeS005G000082P08LogP0_exact hBridge19
theorem q11EdgeS005G000082P08LogP2_exact : (q11EdgeS005G000082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P08LogP2 := by
  have hBridge1 : q11EdgeS005G000082P08LogP2 = N3.frac (6234373365902710244176787956397614087625317281) (37828518575362402308154557643626202402620466338721) := by simp only [q11EdgeS005G000082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P08LogP1 = N3.frac (78958048138886451605841) (6150489295605870925492561) := by simp only [q11EdgeS005G000082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge10 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge9.trans hBridge8
  have hInt11 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37828518575362402308154557643626202402620466338721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78958048138886451605841 : Int) * (78958048138886451605841 : Int) * (37828518575362402308154557643626202402620466338721 : Int) = (6234373365902710244176787956397614087625317281 : Int) * 6150489295605870925492561 * 6150489295605870925492561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P08LogP1 * (q11EdgeS005G000082P08LogY ^ 2)) = N3.frac (6234373365902710244176787956397614087625317281) (37828518575362402308154557643626202402620466338721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37828518575362402308154557643626202402620466338721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37828518575362402308154557643626202402620466338721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6234373365902710244176787956397614087625317281 : Int) * 37828518575362402308154557643626202402620466338721 = (6234373365902710244176787956397614087625317281 : Int) * 37828518575362402308154557643626202402620466338721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P08LogP1 * (q11EdgeS005G000082P08LogY ^ 2)) = q11EdgeS005G000082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 1 q11EdgeS005G000082P08LogP1 q11EdgeS005G000082P08LogP2 q11EdgeS005G000082P08LogP1_exact hBridge19
theorem q11EdgeS005G000082P08LogP3_exact : (q11EdgeS005G000082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P08LogP3 := by
  have hBridge1 : q11EdgeS005G000082P08LogP3 = N3.frac (492253952340737753565993375413986093102112765678197739368069577838321) (232663898566394305701055251827246199984637002835626404737904395107191754481) := by simp only [q11EdgeS005G000082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P08LogP2 = N3.frac (6234373365902710244176787956397614087625317281) (37828518575362402308154557643626202402620466338721) := by simp only [q11EdgeS005G000082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge10 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge9.trans hBridge8
  have hInt11 : (37828518575362402308154557643626202402620466338721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (232663898566394305701055251827246199984637002835626404737904395107191754481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6234373365902710244176787956397614087625317281 : Int) * (78958048138886451605841 : Int) * (232663898566394305701055251827246199984637002835626404737904395107191754481 : Int) = (492253952340737753565993375413986093102112765678197739368069577838321 : Int) * 37828518575362402308154557643626202402620466338721 * 6150489295605870925492561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P08LogP2 * (q11EdgeS005G000082P08LogY ^ 2)) = N3.frac (492253952340737753565993375413986093102112765678197739368069577838321) (232663898566394305701055251827246199984637002835626404737904395107191754481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (232663898566394305701055251827246199984637002835626404737904395107191754481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (232663898566394305701055251827246199984637002835626404737904395107191754481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (492253952340737753565993375413986093102112765678197739368069577838321 : Int) * 232663898566394305701055251827246199984637002835626404737904395107191754481 = (492253952340737753565993375413986093102112765678197739368069577838321 : Int) * 232663898566394305701055251827246199984637002835626404737904395107191754481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P08LogP2 * (q11EdgeS005G000082P08LogY ^ 2)) = q11EdgeS005G000082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 2 q11EdgeS005G000082P08LogP2 q11EdgeS005G000082P08LogP3 q11EdgeS005G000082P08LogP2_exact hBridge19
theorem q11EdgeS005G000082P08LogP4_exact : (q11EdgeS005G000082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P08LogP4 := by
  have hBridge1 : q11EdgeS005G000082P08LogP4 = N3.frac (38867411265477088631031712158177849369423265442324660916432119562597048760931296595917232961) (1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841) := by simp only [q11EdgeS005G000082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P08LogP3 = N3.frac (492253952340737753565993375413986093102112765678197739368069577838321) (232663898566394305701055251827246199984637002835626404737904395107191754481) := by simp only [q11EdgeS005G000082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge10 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge9.trans hBridge8
  have hInt11 : (232663898566394305701055251827246199984637002835626404737904395107191754481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (492253952340737753565993375413986093102112765678197739368069577838321 : Int) * (78958048138886451605841 : Int) * (1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841 : Int) = (38867411265477088631031712158177849369423265442324660916432119562597048760931296595917232961 : Int) * 232663898566394305701055251827246199984637002835626404737904395107191754481 * 6150489295605870925492561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P08LogP3 * (q11EdgeS005G000082P08LogY ^ 2)) = N3.frac (38867411265477088631031712158177849369423265442324660916432119562597048760931296595917232961) (1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38867411265477088631031712158177849369423265442324660916432119562597048760931296595917232961 : Int) * 1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841 = (38867411265477088631031712158177849369423265442324660916432119562597048760931296595917232961 : Int) * 1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P08LogP3 * (q11EdgeS005G000082P08LogY ^ 2)) = q11EdgeS005G000082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 3 q11EdgeS005G000082P08LogP3 q11EdgeS005G000082P08LogP4 q11EdgeS005G000082P08LogP3_exact hBridge19
theorem q11EdgeS005G000082P08LogP5_exact : (q11EdgeS005G000082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P08LogP5 := by
  have hBridge1 : q11EdgeS005G000082P08LogP5 = N3.frac (3068894929733437540796259188371938046463447576466223502159549188470356343452882034725723341568523364660603745325201) (8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801) := by simp only [q11EdgeS005G000082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P08LogP4 = N3.frac (38867411265477088631031712158177849369423265442324660916432119562597048760931296595917232961) (1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841) := by simp only [q11EdgeS005G000082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge10 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge9.trans hBridge8
  have hInt11 : (1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38867411265477088631031712158177849369423265442324660916432119562597048760931296595917232961 : Int) * (78958048138886451605841 : Int) * (8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801 : Int) = (3068894929733437540796259188371938046463447576466223502159549188470356343452882034725723341568523364660603745325201 : Int) * 1430996817606538315516426451018599806846038121684112069167699642386930759416925450093169842703915841 * 6150489295605870925492561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P08LogP4 * (q11EdgeS005G000082P08LogY ^ 2)) = N3.frac (3068894929733437540796259188371938046463447576466223502159549188470356343452882034725723341568523364660603745325201) (8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3068894929733437540796259188371938046463447576466223502159549188470356343452882034725723341568523364660603745325201 : Int) * 8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801 = (3068894929733437540796259188371938046463447576466223502159549188470356343452882034725723341568523364660603745325201 : Int) * 8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P08LogP4 * (q11EdgeS005G000082P08LogY ^ 2)) = q11EdgeS005G000082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 4 q11EdgeS005G000082P08LogP4 q11EdgeS005G000082P08LogP5 q11EdgeS005G000082P08LogP4_exact hBridge19
theorem q11EdgeS005G000082P08LogP6_exact : (q11EdgeS005G000082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P08LogP6 := by
  have hBridge1 : q11EdgeS005G000082P08LogP6 = N3.frac (242313953595077315693026880411908212028352530195728398789648235243207378061878496575788359436839841234573392639872833642517841423216099041) (54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361) := by simp only [q11EdgeS005G000082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P08LogP5 = N3.frac (3068894929733437540796259188371938046463447576466223502159549188470356343452882034725723341568523364660603745325201) (8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801) := by simp only [q11EdgeS005G000082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge10 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge9.trans hBridge8
  have hInt11 : (8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3068894929733437540796259188371938046463447576466223502159549188470356343452882034725723341568523364660603745325201 : Int) * (78958048138886451605841 : Int) * (54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361 : Int) = (242313953595077315693026880411908212028352530195728398789648235243207378061878496575788359436839841234573392639872833642517841423216099041 : Int) * 8801330608735080797851296162391713223697817966898841641826143130681291971056470673283731955060418600055889917600906415558801 * 6150489295605870925492561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P08LogP5 * (q11EdgeS005G000082P08LogY ^ 2)) = N3.frac (242313953595077315693026880411908212028352530195728398789648235243207378061878496575788359436839841234573392639872833642517841423216099041) (54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (242313953595077315693026880411908212028352530195728398789648235243207378061878496575788359436839841234573392639872833642517841423216099041 : Int) * 54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361 = (242313953595077315693026880411908212028352530195728398789648235243207378061878496575788359436839841234573392639872833642517841423216099041 : Int) * 54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P08LogP5 * (q11EdgeS005G000082P08LogY ^ 2)) = q11EdgeS005G000082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08LogY ^ 2) 5 q11EdgeS005G000082P08LogP5 q11EdgeS005G000082P08LogP6 q11EdgeS005G000082P08LogP5_exact hBridge19
def q11EdgeS005G000082P08LogPositive : QI := ⟨((62557886147 : Rat) / 274877906944), ((15639471537 : Rat) / 68719476736)⟩
theorem q11EdgeS005G000082P08LogPositive_exact : logPos q11EdgeS005G000082P08LogArgument q11EdgeS005G000082P08LogK = q11EdgeS005G000082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P08LogArgument q11EdgeS005G000082P08LogK q11EdgeS005G000082P08LogDown q11EdgeS005G000082P08LogUp q11EdgeS005G000082P08LogY q11EdgeS005G000082P08LogH0 q11EdgeS005G000082P08LogP6 q11EdgeS005G000082P08LogPositive
    q11EdgeS005G000082P08LogDown_exact q11EdgeS005G000082P08LogUp_exact q11EdgeS005G000082P08LogY_exact q11EdgeS005G000082P08LogH0_exact q11EdgeS005G000082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P08LogDown = N3.frac (1380506375305) (1099511627776) := by simp only [q11EdgeS005G000082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P08LogUp = N3.frac (690253187653) (549755813888) := by simp only [q11EdgeS005G000082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P08LogY = N3.frac (280994747529) (2480018003081) := by simp only [q11EdgeS005G000082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P08LogH0 = N3.frac (3403125226916267567612265195043766198067405289527415580305813378812100915600566955509351093469389475137773709264382149585987532) (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385) := by simp only [q11EdgeS005G000082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P08LogP6 = N3.frac (242313953595077315693026880411908212028352530195728398789648235243207378061878496575788359436839841234573392639872833642517841423216099041) (54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361) := by simp only [q11EdgeS005G000082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1380506375305 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2480018003081 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2480018003081 ≤ (280994747529 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G000082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (280994747529 : Int) * (3403125226916267567612265195043766198067405289527415580305813378812100915600566955509351093469389475137773709264382149585987532 : Int) * (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 : Int) = (956260313946907440384219395845117024931254757054875288711893054990296734709251049072610286108051176256108545925878910435088878430481808428 : Int) * 2480018003081 * 3388512284363006107172749022520809591123659917256054032103065105312297408856741209214236802698261161021517618276348969990138385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0) = N3.frac (956260313946907440384219395845117024931254757054875288711893054990296734709251049072610286108051176256108545925878910435088878430481808428) (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (956260313946907440384219395845117024931254757054875288711893054990296734709251049072610286108051176256108545925878910435088878430481808428 : Int) * (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 : Int) = (1912520627893814880768438791690234049862509514109750577423786109980593469418502098145220572216102352512217091851757820870177756860963616856 : Int) * 1 * 8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) = N3.frac (1912520627893814880768438791690234049862509514109750577423786109980593469418502098145220572216102352512217091851757820870177756860963616856) (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (134249548997958008079123581053222372469380311835353907613900792422936835925181596572077701794597711053031061459199474809187330175423223730496189380380572906011241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (280994747529 : Int) * (242313953595077315693026880411908212028352530195728398789648235243207378061878496575788359436839841234573392639872833642517841423216099041 : Int) * (134249548997958008079123581053222372469380311835353907613900792422936835925181596572077701794597711053031061459199474809187330175423223730496189380380572906011241 : Int) = (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689 : Int) * 2480018003081 * 54132489696113418259624784737577876730291019512490343415216359058948456690460069849803600855861859396230459883522388913328391138071760218714983579361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) = N3.frac (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689) (134249548997958008079123581053222372469380311835353907613900792422936835925181596572077701794597711053031061459199474809187330175423223730496189380380572906011241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2480018003081 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (280994747529 : Int) * (280994747529 : Int) * (6150489295605870925492561 : Int) = (78958048138886451605841 : Int) * 2480018003081 * 2480018003081 := by decide +kernel
  have hBridge36 : (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) = N3.frac (78958048138886451605841) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G000082P08LogY ^ 2) = (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogY) := pow_two q11EdgeS005G000082P08LogY
  have hBridge38 : (q11EdgeS005G000082P08LogY ^ 2) = N3.frac (78958048138886451605841) (6150489295605870925492561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6150489295605870925492561 - (78958048138886451605841 : Int) * 1) * (6150489295605870925492561 : Int) = (6071531247466984473886720 : Int) * 1 * 6150489295605870925492561 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2)) = N3.frac (6071531247466984473886720) (6150489295605870925492561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (134249548997958008079123581053222372469380311835353907613900792422936835925181596572077701794597711053031061459199474809187330175423223730496189380380572906011241 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6150489295605870925492561 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (132526095489961881500713905368303931157645808079104289516238662804828440191216582926517252203734023396775391723922886958495101409032454669186855226569923043000320 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6071531247466984473886720 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689 : Int) * 6150489295605870925492561 * (132526095489961881500713905368303931157645808079104289516238662804828440191216582926517252203734023396775391723922886958495101409032454669186855226569923043000320 : Int) = (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689 : Int) * 134249548997958008079123581053222372469380311835353907613900792422936835925181596572077701794597711053031061459199474809187330175423223730496189380380572906011241 * (6071531247466984473886720 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))) = N3.frac (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689) (132526095489961881500713905368303931157645808079104289516238662804828440191216582926517252203734023396775391723922886958495101409032454669186855226569923043000320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (132526095489961881500713905368303931157645808079104289516238662804828440191216582926517252203734023396775391723922886958495101409032454669186855226569923043000320 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689 : Int) * (66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160 : Int) = (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689 : Int) * 1 * 132526095489961881500713905368303931157645808079104289516238662804828440191216582926517252203734023396775391723922886958495101409032454669186855226569923043000320 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2)))) = N3.frac (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689) (66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G000082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G000082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G000082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G000082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((690253187653 : Int) * 1099511627776 - (1380506375305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G000082P08LogUp - q11EdgeS005G000082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1380506375305 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1380506375305 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1380506375305 : Int) = (1 : Int) * 1099511627776 * (1380506375305 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G000082P08LogUp - q11EdgeS005G000082P08LogDown) / q11EdgeS005G000082P08LogDown) = N3.frac (1) (1380506375305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1912520627893814880768438791690234049862509514109750577423786109980593469418502098145220572216102352512217091851757820870177756860963616856 : Int) * 66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160 - (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689 : Int) * 8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185) * (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) = (1161192875363004579570948204776568495292488428099709996823956157291628477044431970783417065472851319605350923224968251052876805965999354931362525622771651363139179 : Int) * 8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 * 66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) = N3.frac (1161192875363004579570948204776568495292488428099709996823956157291628477044431970783417065472851319605350923224968251052876805965999354931362525622771651363139179) (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G000082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1161192875363004579570948204776568495292488428099709996823956157291628477044431970783417065472851319605350923224968251052876805965999354931362525622771651363139179 : Int) * 1 + (0 : Int) * 5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320) * (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) = (1161192875363004579570948204776568495292488428099709996823956157291628477044431970783417065472851319605350923224968251052876805965999354931362525622771651363139179 : Int) * 5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) + ((q11EdgeS005G000082P08LogK : Rat) * L2.lo)) = N3.frac (1161192875363004579570948204776568495292488428099709996823956157291628477044431970783417065472851319605350923224968251052876805965999354931362525622771651363139179) (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1020450935272706487555497071335940269913872722209103029275037703597178989472367688534182841968751980155170516274206229580412280849549900952738785244588407431102464 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1912520627893814880768438791690234049862509514109750577423786109980593469418502098145220572216102352512217091851757820870177756860963616856 : Int) * 66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160 + (68088948213202572220397117927154623564028720212157050372152635040885457110687601484787741074091915809317394130862053708045118290594665789234054019689 : Int) * 8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185) * (1020450935272706487555497071335940269913872722209103029275037703597178989472367688534182841968751980155170516274206229580412280849549900952738785244588407431102464 : Int) = (232238575074698055519156280179701930290654048025714083947325668609787996568145666235692591220301726346152215651920625949805912447407660629622820830862739136434257 : Int) * 8403571468881380028020768501533252898945931170925520813654081789255936784785265936880692792543199837147604717749770201766434193830546364185 * 66263047744980940750356952684151965578822904039552144758119331402414220095608291463258626101867011698387695861961443479247550704516227334593427613284961521500160 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) = N3.frac (232238575074698055519156280179701930290654048025714083947325668609787996568145666235692591220301726346152215651920625949805912447407660629622820830862739136434257) (1020450935272706487555497071335940269913872722209103029275037703597178989472367688534182841968751980155170516274206229580412280849549900952738785244588407431102464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1020450935272706487555497071335940269913872722209103029275037703597178989472367688534182841968751980155170516274206229580412280849549900952738785244588407431102464 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1380506375305 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((232238575074698055519156280179701930290654048025714083947325668609787996568145666235692591220301726346152215651920625949805912447407660629622820830862739136434257 : Int) * 1380506375305 + (1 : Int) * 1020450935272706487555497071335940269913872722209103029275037703597178989472367688534182841968751980155170516274206229580412280849549900952738785244588407431102464) * (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) = (1161192875377186207413734087892296200119932358227255344383170893878652529814604904635307357517860926212455384150699858139426548986795963952521228286152290825212309 : Int) * 1020450935272706487555497071335940269913872722209103029275037703597178989472367688534182841968751980155170516274206229580412280849549900952738785244588407431102464 * 1380506375305 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) + ((q11EdgeS005G000082P08LogUp - q11EdgeS005G000082P08LogDown) / q11EdgeS005G000082P08LogDown)) = N3.frac (1161192875377186207413734087892296200119932358227255344383170893878652529814604904635307357517860926212455384150699858139426548986795963952521228286152290825212309) (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G000082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1161192875377186207413734087892296200119932358227255344383170893878652529814604904635307357517860926212455384150699858139426548986795963952521228286152290825212309 : Int) * 1 + (0 : Int) * 5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320) * (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Int) = (1161192875377186207413734087892296200119932358227255344383170893878652529814604904635307357517860926212455384150699858139426548986795963952521228286152290825212309 : Int) * 5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) + ((q11EdgeS005G000082P08LogUp - q11EdgeS005G000082P08LogDown) / q11EdgeS005G000082P08LogDown)) + ((q11EdgeS005G000082P08LogK : Rat) * L2.hi)) = N3.frac (1161192875377186207413734087892296200119932358227255344383170893878652529814604904635307357517860926212455384150699858139426548986795963952521228286152290825212309) (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Nat) := by decide +kernel
  have hInt113 : (250231544588 : Int) * 5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 ≤ (1161192875363004579570948204776568495292488428099709996823956157291628477044431970783417065472851319605350923224968251052876805965999354931362525622771651363139179 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1161192875363004579570948204776568495292488428099709996823956157291628477044431970783417065472851319605350923224968251052876805965999354931362525622771651363139179 : Int) * 1099511627776 < ((250231544588 : Int)+1) * 5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) + ((q11EdgeS005G000082P08LogK : Rat) * L2.lo))) = N3.frac (250231544588) 1099511627776 := root129_rdn_cert (250231544588 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 : Nat) := by decide +kernel
  have hInt117 : ((250231544592 : Int)-1) * 5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 < (1161192875377186207413734087892296200119932358227255344383170893878652529814604904635307357517860926212455384150699858139426548986795963952521228286152290825212309 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1161192875377186207413734087892296200119932358227255344383170893878652529814604904635307357517860926212455384150699858139426548986795963952521228286152290825212309 : Int) * 1099511627776 ≤ (250231544592 : Int) * 5102254676363532437777485356679701349569363611045515146375188517985894947361838442670914209843759900775852581371031147902061404247749504763693926222942037155512320 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) + ((q11EdgeS005G000082P08LogUp - q11EdgeS005G000082P08LogDown) / q11EdgeS005G000082P08LogDown)) + ((q11EdgeS005G000082P08LogK : Rat) * L2.hi))) = N3.frac (250231544592) 1099511627776 := root129_rup_cert (250231544592 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G000082P08LogPositive.lo = N3.frac (62557886147) (274877906944) := by simp only [q11EdgeS005G000082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G000082P08LogPositive.hi = N3.frac (15639471537) (68719476736) := by simp only [q11EdgeS005G000082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (250231544588 : Int) * 274877906944 = (62557886147 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) + ((q11EdgeS005G000082P08LogK : Rat) * L2.lo))) = q11EdgeS005G000082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (250231544592 : Int) * 68719476736 = (15639471537 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P08LogY * q11EdgeS005G000082P08LogP6) / ((1 : Rat) - (q11EdgeS005G000082P08LogY ^ 2))))) + ((q11EdgeS005G000082P08LogUp - q11EdgeS005G000082P08LogDown) / q11EdgeS005G000082P08LogDown)) + ((q11EdgeS005G000082P08LogK : Rat) * L2.hi))) = q11EdgeS005G000082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G000082P08LogValue : QI := ⟨((62557886147 : Rat) / 274877906944), ((15639471537 : Rat) / 68719476736)⟩
theorem q11EdgeS005G000082P08LogValue_exact : logI q11EdgeS005G000082P08LogArgument = q11EdgeS005G000082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P08LogArgument q11EdgeS005G000082P08LogK q11EdgeS005G000082P08LogPositive q11EdgeS005G000082P08LogValue q11EdgeS005G000082P08LogK_exact q11EdgeS005G000082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P08LogArgument = N3.frac (265208749502738940733612266897243132803521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (265208749502738940733612266897243132803521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P08LogPositive.lo = N3.frac (62557886147) (274877906944) := by simp only [q11EdgeS005G000082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P08LogPositive.hi = N3.frac (15639471537) (68719476736) := by simp only [q11EdgeS005G000082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P08LogValue.lo = N3.frac (62557886147) (274877906944) := by simp only [q11EdgeS005G000082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P08LogValue.hi = N3.frac (15639471537) (68719476736) := by simp only [q11EdgeS005G000082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (62557886147 : Int) * 274877906944 = (62557886147 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P08LogPositive.lo = q11EdgeS005G000082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15639471537 : Int) * 68719476736 = (15639471537 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P08LogPositive.hi = q11EdgeS005G000082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P08AtanMagnitude : Rat := ((155413568475526759711 : Rat) / 490973901787500000000)
def q11EdgeS005G000082P08AtanReduced : Rat := ((155413568475526759711 : Rat) / 490973901787500000000)
def q11EdgeS005G000082P08AtanRatio : Rat := ((130680372114607038844 : Rat) / 2119309175625526759711)
def q11EdgeS005G000082P08AtanDown : Rat := ((67797842011 : Rat) / 1099511627776)
def q11EdgeS005G000082P08AtanUp : Rat := ((16949460503 : Rat) / 274877906944)
def q11EdgeS005G000082P08AtanIndex : Nat := 1
theorem q11EdgeS005G000082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P08AtanArgument = q11EdgeS005G000082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P08AtanArgument = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 490973901787500000000 ≤ (155413568475526759711 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P08AtanMagnitude = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (155413568475526759711 : Int) * 490973901787500000000 = (155413568475526759711 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P08AtanArgument = q11EdgeS005G000082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P08AtanMagnitude = q11EdgeS005G000082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P08AtanMagnitude = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (155413568475526759711 : Int) * 1 ≤ (1 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P08AtanReduced = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (155413568475526759711 : Int) * 490973901787500000000 = (155413568475526759711 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P08AtanMagnitude = q11EdgeS005G000082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P08AtanIndex_exact : atIdx q11EdgeS005G000082P08AtanReduced = q11EdgeS005G000082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P08AtanReduced = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 490973901787500000000 ≤ (155413568475526759711 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (155413568475526759711 : Int) * 8 < (3 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G000082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G000082P08AtanIndex]
theorem q11EdgeS005G000082P08AtanRatio_exact : (q11EdgeS005G000082P08AtanReduced - (q11EdgeS005G000082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P08AtanReduced * ((q11EdgeS005G000082P08AtanIndex : Rat) / 4)) = q11EdgeS005G000082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P08AtanReduced = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G000082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G000082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((155413568475526759711 : Int) * 4 - (1 : Int) * 490973901787500000000) * (490973901787500000000 : Int) = (32670093028651759711 : Int) * 490973901787500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P08AtanReduced - ((q11EdgeS005G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (32670093028651759711) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1963895607150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (155413568475526759711 : Int) * (1 : Int) * (1963895607150000000000 : Int) = (155413568475526759711 : Int) * 490973901787500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P08AtanReduced * ((q11EdgeS005G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (155413568475526759711) (1963895607150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1963895607150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1963895607150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1963895607150000000000 + (155413568475526759711 : Int) * 1) * (1963895607150000000000 : Int) = (2119309175625526759711 : Int) * 1 * 1963895607150000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P08AtanReduced * ((q11EdgeS005G000082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2119309175625526759711) (1963895607150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1963895607150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2119309175625526759711 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2119309175625526759711 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (32670093028651759711 : Int) * 1963895607150000000000 * (2119309175625526759711 : Int) = (130680372114607038844 : Int) * 490973901787500000000 * (2119309175625526759711 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P08AtanReduced - ((q11EdgeS005G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P08AtanReduced * ((q11EdgeS005G000082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (130680372114607038844) (2119309175625526759711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P08AtanRatio = N3.frac (130680372114607038844) (2119309175625526759711) := by simp only [q11EdgeS005G000082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2119309175625526759711 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2119309175625526759711 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (130680372114607038844 : Int) * 2119309175625526759711 = (130680372114607038844 : Int) * 2119309175625526759711 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P08AtanReduced - ((q11EdgeS005G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P08AtanReduced * ((q11EdgeS005G000082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P08AtanDown_exact : rdn q11EdgeS005G000082P08AtanRatio = q11EdgeS005G000082P08AtanDown := by
  have hBridge1 : q11EdgeS005G000082P08AtanRatio = N3.frac (130680372114607038844) (2119309175625526759711) := by simp only [q11EdgeS005G000082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2119309175625526759711 : Nat) := by decide +kernel
  have hInt3 : (67797842011 : Int) * 2119309175625526759711 ≤ (130680372114607038844 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (130680372114607038844 : Int) * 1099511627776 < ((67797842011 : Int)+1) * 2119309175625526759711 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P08AtanRatio) = N3.frac (67797842011) 1099511627776 := root129_rdn_cert (67797842011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67797842011 : Int) * 1099511627776 = (67797842011 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P08AtanRatio) = q11EdgeS005G000082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P08AtanUp_exact : rup q11EdgeS005G000082P08AtanRatio = q11EdgeS005G000082P08AtanUp := by
  have hBridge1 : q11EdgeS005G000082P08AtanRatio = N3.frac (130680372114607038844) (2119309175625526759711) := by simp only [q11EdgeS005G000082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2119309175625526759711 : Nat) := by decide +kernel
  have hInt3 : ((67797842012 : Int)-1) * 2119309175625526759711 < (130680372114607038844 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (130680372114607038844 : Int) * 1099511627776 ≤ (67797842012 : Int) * 2119309175625526759711 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P08AtanRatio) = N3.frac (67797842012) 1099511627776 := root129_rup_cert (67797842012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P08AtanUp = N3.frac (16949460503) (274877906944) := by simp only [q11EdgeS005G000082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67797842012 : Int) * 274877906944 = (16949460503 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P08AtanRatio) = q11EdgeS005G000082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P08AtanH0 : Rat := ((8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G000082P08AtanH1 : Rat := ((2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G000082P08AtanH2 : Rat := ((1221109477701696985892333895256280994094083716626260877481245751119083019693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G000082P08AtanH3 : Rat := ((144262113044972258837566423577211658680156176891215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G000082P08AtanH4 : Rat := ((13256815089328784273050847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G000082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P08AtanP1 : Rat := ((4596547381348516524121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G000082P08AtanP2 : Rat := ((21128247828981904593488675521787383574822641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G000082P08AtanP3 : Rat := ((97116992230789252949716078957959723091722782956741375170373423561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G000082P08AtanP4 : Rat := ((446402856322878564774324799702316268512996891155683888315506792040442403498074606214881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G000082P08AtanP5 : Rat := ((2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G000082P08AtanP6 : Rat := ((9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G000082P08AtanH6_exact : hsum (-q11EdgeS005G000082P08AtanDown ^ 2) 6 0 = q11EdgeS005G000082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge8 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (-4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P08AtanH5_exact : hsum (-q11EdgeS005G000082P08AtanDown ^ 2) 5 1 = q11EdgeS005G000082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge8 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (-4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4596547381348516524121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH6)) = q11EdgeS005G000082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P08AtanDown ^ 2) 5 0 q11EdgeS005G000082P08AtanH6 q11EdgeS005G000082P08AtanH5 q11EdgeS005G000082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_27ac7f15585f6a53 : q11EdgeS005G000082P08AtanH4 = N3.frac (13256815089328784273050847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanH4_exact : hsum (-q11EdgeS005G000082P08AtanDown ^ 2) 4 2 = q11EdgeS005G000082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge8 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (-4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P08AtanH4 = N3.frac (13256815089328784273050847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27ac7f15585f6a53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4596547381348516524121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4596547381348516524121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH5) = N3.frac (-4596547381348516524121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4596547381348516524121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256815089328784273050847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH5)) = N3.frac (13256815089328784273050847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256815089328784273050847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256815089328784273050847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH5)) = q11EdgeS005G000082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P08AtanDown ^ 2) 4 1 q11EdgeS005G000082P08AtanH5 q11EdgeS005G000082P08AtanH4 q11EdgeS005G000082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_859aca7b8885e63e : q11EdgeS005G000082P08AtanH3 = N3.frac (144262113044972258837566423577211658680156176891215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanH3_exact : hsum (-q11EdgeS005G000082P08AtanDown ^ 2) 3 3 = q11EdgeS005G000082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge8 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (-4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P08AtanH3 = N3.frac (144262113044972258837566423577211658680156176891215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_859aca7b8885e63e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P08AtanH4 = N3.frac (13256815089328784273050847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27ac7f15585f6a53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4596547381348516524121 : Int) * (13256815089328784273050847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60935578683875723514053551671480037968734980487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH4) = N3.frac (-60935578683875723514053551671480037968734980487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60935578683875723514053551671480037968734980487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144262113044972258837566423577211658680156176891215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH4)) = N3.frac (144262113044972258837566423577211658680156176891215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144262113044972258837566423577211658680156176891215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144262113044972258837566423577211658680156176891215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH4)) = q11EdgeS005G000082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P08AtanDown ^ 2) 3 2 q11EdgeS005G000082P08AtanH4 q11EdgeS005G000082P08AtanH3 q11EdgeS005G000082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_96de65bea1f5dbe2 : q11EdgeS005G000082P08AtanH2 = N3.frac (1221109477701696985892333895256280994094083716626260877481245751119083019693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanH2_exact : hsum (-q11EdgeS005G000082P08AtanDown ^ 2) 2 4 = q11EdgeS005G000082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge8 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (-4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P08AtanH2 = N3.frac (1221109477701696985892333895256280994094083716626260877481245751119083019693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96de65bea1f5dbe2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P08AtanH3 = N3.frac (144262113044972258837566423577211658680156176891215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_859aca7b8885e63e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4596547381348516524121 : Int) * (144262113044972258837566423577211658680156176891215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-663107637944670901778254551712307474872524781708612099405469275340497015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH3) = N3.frac (-663107637944670901778254551712307474872524781708612099405469275340497015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-663107637944670901778254551712307474872524781708612099405469275340497015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221109477701696985892333895256280994094083716626260877481245751119083019693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH3)) = N3.frac (1221109477701696985892333895256280994094083716626260877481245751119083019693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221109477701696985892333895256280994094083716626260877481245751119083019693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221109477701696985892333895256280994094083716626260877481245751119083019693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH3)) = q11EdgeS005G000082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P08AtanDown ^ 2) 2 3 q11EdgeS005G000082P08AtanH3 q11EdgeS005G000082P08AtanH2 q11EdgeS005G000082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b7cbaf78a80a018f : q11EdgeS005G000082P08AtanH1 = N3.frac (2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanH1_exact : hsum (-q11EdgeS005G000082P08AtanDown ^ 2) 1 5 = q11EdgeS005G000082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge8 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (-4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P08AtanH1 = N3.frac (2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7cbaf78a80a018f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P08AtanH2 = N3.frac (1221109477701696985892333895256280994094083716626260877481245751119083019693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96de65bea1f5dbe2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4596547381348516524121 : Int) * (1221109477701696985892333895256280994094083716626260877481245751119083019693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5612887572069590010498806503444165309918308517808130178378151611772530083836453234009236952514853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH2) = N3.frac (-5612887572069590010498806503444165309918308517808130178378151611772530083836453234009236952514853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5612887572069590010498806503444165309918308517808130178378151611772530083836453234009236952514853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH2)) = N3.frac (2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH2)) = q11EdgeS005G000082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P08AtanDown ^ 2) 1 4 q11EdgeS005G000082P08AtanH2 q11EdgeS005G000082P08AtanH1 q11EdgeS005G000082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9fe3b14bd9048a5 : q11EdgeS005G000082P08AtanH0 = N3.frac (8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanH0_exact : hsum (-q11EdgeS005G000082P08AtanDown ^ 2) 0 6 = q11EdgeS005G000082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge8 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (-4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P08AtanH0 = N3.frac (8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9fe3b14bd9048a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P08AtanH1 = N3.frac (2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7cbaf78a80a018f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4596547381348516524121 : Int) * (2461452138916581555155751264122388527056205414804125819110454905422891253192803382042511973459230427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11314181383451717868569483358563507324859035302201840837397954171766521227120288126924380420426396631947896879921642629667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH1) = N3.frac (-11314181383451717868569483358563507324859035302201840837397954171766521227120288126924380420426396631947896879921642629667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11314181383451717868569483358563507324859035302201840837397954171766521227120288126924380420426396631947896879921642629667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH1)) = N3.frac (8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P08AtanDown ^ 2)) * q11EdgeS005G000082P08AtanH1)) = q11EdgeS005G000082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P08AtanDown ^ 2) 0 5 q11EdgeS005G000082P08AtanH1 q11EdgeS005G000082P08AtanH0 q11EdgeS005G000082P08AtanH1_exact hBridge33
theorem q11EdgeS005G000082P08AtanP0_exact : (q11EdgeS005G000082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a4d4d55ca15e2b3 : q11EdgeS005G000082P08AtanP1 = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanP1_exact : (q11EdgeS005G000082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P08AtanP1 = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a4d4d55ca15e2b3
  have hBridge2 : q11EdgeS005G000082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge10 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4596547381348516524121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P08AtanP0 * (q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4596547381348516524121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4596547381348516524121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P08AtanP0 * (q11EdgeS005G000082P08AtanDown ^ 2)) = q11EdgeS005G000082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08AtanDown ^ 2) 0 q11EdgeS005G000082P08AtanP0 q11EdgeS005G000082P08AtanP1 q11EdgeS005G000082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_155d9a2374bd1d41 : q11EdgeS005G000082P08AtanP2 = N3.frac (21128247828981904593488675521787383574822641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanP2_exact : (q11EdgeS005G000082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P08AtanP2 = N3.frac (21128247828981904593488675521787383574822641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_155d9a2374bd1d41
  have hBridge2 : q11EdgeS005G000082P08AtanP1 = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a4d4d55ca15e2b3
  have hBridge3 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge10 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4596547381348516524121 : Int) * (4596547381348516524121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21128247828981904593488675521787383574822641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P08AtanP1 * (q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (21128247828981904593488675521787383574822641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21128247828981904593488675521787383574822641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21128247828981904593488675521787383574822641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P08AtanP1 * (q11EdgeS005G000082P08AtanDown ^ 2)) = q11EdgeS005G000082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08AtanDown ^ 2) 1 q11EdgeS005G000082P08AtanP1 q11EdgeS005G000082P08AtanP2 q11EdgeS005G000082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3a84f6523bea2287 : q11EdgeS005G000082P08AtanP3 = N3.frac (97116992230789252949716078957959723091722782956741375170373423561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanP3_exact : (q11EdgeS005G000082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P08AtanP3 = N3.frac (97116992230789252949716078957959723091722782956741375170373423561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a84f6523bea2287
  have hBridge2 : q11EdgeS005G000082P08AtanP2 = N3.frac (21128247828981904593488675521787383574822641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_155d9a2374bd1d41
  have hBridge3 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge10 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21128247828981904593488675521787383574822641 : Int) * (4596547381348516524121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (97116992230789252949716078957959723091722782956741375170373423561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P08AtanP2 * (q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (97116992230789252949716078957959723091722782956741375170373423561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97116992230789252949716078957959723091722782956741375170373423561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (97116992230789252949716078957959723091722782956741375170373423561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P08AtanP2 * (q11EdgeS005G000082P08AtanDown ^ 2)) = q11EdgeS005G000082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08AtanDown ^ 2) 2 q11EdgeS005G000082P08AtanP2 q11EdgeS005G000082P08AtanP3 q11EdgeS005G000082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3685b7ba4604a486 : q11EdgeS005G000082P08AtanP4 = N3.frac (446402856322878564774324799702316268512996891155683888315506792040442403498074606214881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanP4_exact : (q11EdgeS005G000082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P08AtanP4 = N3.frac (446402856322878564774324799702316268512996891155683888315506792040442403498074606214881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3685b7ba4604a486
  have hBridge2 : q11EdgeS005G000082P08AtanP3 = N3.frac (97116992230789252949716078957959723091722782956741375170373423561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a84f6523bea2287
  have hBridge3 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge10 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97116992230789252949716078957959723091722782956741375170373423561 : Int) * (4596547381348516524121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (446402856322878564774324799702316268512996891155683888315506792040442403498074606214881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P08AtanP3 * (q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (446402856322878564774324799702316268512996891155683888315506792040442403498074606214881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446402856322878564774324799702316268512996891155683888315506792040442403498074606214881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (446402856322878564774324799702316268512996891155683888315506792040442403498074606214881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P08AtanP3 * (q11EdgeS005G000082P08AtanDown ^ 2)) = q11EdgeS005G000082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08AtanDown ^ 2) 3 q11EdgeS005G000082P08AtanP3 q11EdgeS005G000082P08AtanP4 q11EdgeS005G000082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_75b1647f0dfa4585 : q11EdgeS005G000082P08AtanP5 = N3.frac (2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanP5_exact : (q11EdgeS005G000082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P08AtanP5 = N3.frac (2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75b1647f0dfa4585
  have hBridge2 : q11EdgeS005G000082P08AtanP4 = N3.frac (446402856322878564774324799702316268512996891155683888315506792040442403498074606214881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3685b7ba4604a486
  have hBridge3 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge10 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446402856322878564774324799702316268512996891155683888315506792040442403498074606214881 : Int) * (4596547381348516524121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P08AtanP4 * (q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P08AtanP4 * (q11EdgeS005G000082P08AtanDown ^ 2)) = q11EdgeS005G000082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08AtanDown ^ 2) 4 q11EdgeS005G000082P08AtanP4 q11EdgeS005G000082P08AtanP5 q11EdgeS005G000082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd087d88dd8f2e1a : q11EdgeS005G000082P08AtanP6 = N3.frac (9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanP6_exact : (q11EdgeS005G000082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P08AtanP6 = N3.frac (9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd087d88dd8f2e1a
  have hBridge2 : q11EdgeS005G000082P08AtanP5 = N3.frac (2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75b1647f0dfa4585
  have hBridge3 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797842011 : Int) * (67797842011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4596547381348516524121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P08AtanDown ^ 2) = (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanDown) := pow_two q11EdgeS005G000082P08AtanDown
  have hBridge10 : (q11EdgeS005G000082P08AtanDown ^ 2) = N3.frac (4596547381348516524121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2051911880257425529137797318799356253644049425917581433918997162069569568826922245465865517050607150545644601 : Int) * (4596547381348516524121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P08AtanP5 * (q11EdgeS005G000082P08AtanDown ^ 2)) = N3.frac (9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P08AtanP5 * (q11EdgeS005G000082P08AtanDown ^ 2)) = q11EdgeS005G000082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P08AtanDown ^ 2) 5 q11EdgeS005G000082P08AtanP5 q11EdgeS005G000082P08AtanP6 q11EdgeS005G000082P08AtanP5_exact hBridge19
def q11EdgeS005G000082P08AtanSeries : QI := ⟨((9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149 : Rat) / (45045 * 2 ^ 520)), ((9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G000082P08AtanShifted : QI := ⟨((4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G000082P08AtanPositive : QI := ⟨((4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G000082P08AtanValue : QI := ⟨((42133624969 : Rat) / 137438953472), ((168534499877 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7cc0478aa225530f : q11EdgeS005G000082P08AtanSeries.lo = N3.frac (9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa111c251cb68461 : q11EdgeS005G000082P08AtanSeries.hi = N3.frac (9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanSeries_exact : atser q11EdgeS005G000082P08AtanRatio = q11EdgeS005G000082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P08AtanRatio q11EdgeS005G000082P08AtanDown q11EdgeS005G000082P08AtanUp q11EdgeS005G000082P08AtanH0 q11EdgeS005G000082P08AtanP6 q11EdgeS005G000082P08AtanSeries
    q11EdgeS005G000082P08AtanDown_exact q11EdgeS005G000082P08AtanUp_exact q11EdgeS005G000082P08AtanH0_exact q11EdgeS005G000082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P08AtanDown = N3.frac (67797842011) (1099511627776) := by simp only [q11EdgeS005G000082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P08AtanUp = N3.frac (16949460503) (274877906944) := by simp only [q11EdgeS005G000082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P08AtanH0 = N3.frac (8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9fe3b14bd9048a5
  have hBridge7 : q11EdgeS005G000082P08AtanP6 = N3.frac (9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd087d88dd8f2e1a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67797842011 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67797842011 : Int) * (8936181646187686545289190447631872637227571536851057631120836716241577489061234451264796768695251189293456594005648421918173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (605853831429830672851106930274636070146828812108628469712986404537874508312787654031480970450023950737677624876481121350819762623765903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanH0) = N3.frac (605853831429830672851106930274636070146828812108628469712986404537874508312787654031480970450023950737677624876481121350819762623765903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67797842011 : Int) * (9431710179955180118070784961951117379763672065468421007830511943829724483383238378600918883733274944655765475444176205895909920721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (639449596674141680706011404965116502418133727211842056198526442633016166810075390357936901698775052561396356484432558457376307516129893209931 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanP6) = N3.frac (639449596674141680706011404965116502418133727211842056198526442633016166810075390357936901698775052561396356484432558457376307516129893209931) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (639449596674141680706011404965116502418133727211842056198526442633016166810075390357936901698775052561396356484432558457376307516129893209931 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (639449596674141680706011404965116502418133727211842056198526442633016166810075390357936901698775052561396356484432558457376307516129893209931 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanP6) / (13 : Rat)) = N3.frac (639449596674141680706011404965116502418133727211842056198526442633016166810075390357936901698775052561396356484432558457376307516129893209931) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((605853831429830672851106930274636070146828812108628469712986404537874508312787654031480970450023950737677624876481121350819762623765903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (639449596674141680706011404965116502418133727211842056198526442633016166810075390357936901698775052561396356484432558457376307516129893209931 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanH0) - ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanP6) / (13 : Rat))) = N3.frac (9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((605853831429830672851106930274636070146828812108628469712986404537874508312787654031480970450023950737677624876481121350819762623765903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (639449596674141680706011404965116502418133727211842056198526442633016166810075390357936901698775052561396356484432558457376307516129893209931 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9521620416463630774650633624321566000740892170235998233832267453394918760741452443722753605527712324139250438646839235309559215499884850319701267861190192530979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanH0) + ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanP6) / (13 : Rat))) = N3.frac (9521620416463630774650633624321566000740892170235998233832267453394918760741452443722753605527712324139250438646839235309559215499884850319701267861190192530979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((16949460503 : Int) * 1099511627776 - (67797842011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082P08AtanUp - q11EdgeS005G000082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9521620416463630774650633624321566000740892170235998233832267453394918760741452443722753605527712324139250438646839235309559215499884850319701267861190192530979 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanH0) + ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P08AtanUp - q11EdgeS005G000082P08AtanDown)) = N3.frac (9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082P08AtanSeries.lo = N3.frac (9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cc0478aa225530f
  have hBridge52 : q11EdgeS005G000082P08AtanSeries.hi = N3.frac (9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa111c251cb68461
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanH0) - ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanP6) / (13 : Rat))) = q11EdgeS005G000082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanH0) + ((q11EdgeS005G000082P08AtanDown * q11EdgeS005G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P08AtanUp - q11EdgeS005G000082P08AtanDown)) = q11EdgeS005G000082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_63e31de8e4ced6d3 : q11EdgeS005G000082P08AtanShifted.lo = N3.frac (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_824bb926a8280a91 : q11EdgeS005G000082P08AtanShifted.hi = N3.frac (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanShifted_exact : atanS q11EdgeS005G000082P08AtanReduced = q11EdgeS005G000082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P08AtanReduced q11EdgeS005G000082P08AtanRatio q11EdgeS005G000082P08AtanIndex q11EdgeS005G000082P08AtanSeries q11EdgeS005G000082P08AtanShifted
    q11EdgeS005G000082P08AtanIndex_exact q11EdgeS005G000082P08AtanRatio_exact q11EdgeS005G000082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P08AtanSeries.lo = N3.frac (9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cc0478aa225530f
  have hBridge9 : q11EdgeS005G000082P08AtanSeries.hi = N3.frac (9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa111c251cb68461
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9521620416463626343264928672519718708081855761978636476165537875329469304953204996920717611705257143636521666135724984832808778382254740701890181081030247709149 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G000082P08AtanSeries.lo) = N3.frac (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9521620416604249938099617494384150047956925346478443837168611078885369485987777313697889947886031512551745434487733639421922976828210304384174808672812033508899 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G000082P08AtanSeries.hi) = N3.frac (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P08AtanShifted.lo = N3.frac (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63e31de8e4ced6d3
  have hBridge21 : q11EdgeS005G000082P08AtanShifted.hi = N3.frac (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_824bb926a8280a91
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G000082P08AtanSeries.lo) = q11EdgeS005G000082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G000082P08AtanSeries.hi) = q11EdgeS005G000082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5c9bbf2ad3edb7c7 : q11EdgeS005G000082P08AtanPositive.lo = N3.frac (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_517cd72f3e68862a : q11EdgeS005G000082P08AtanPositive.hi = N3.frac (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P08AtanPositive_exact : atanP q11EdgeS005G000082P08AtanMagnitude = q11EdgeS005G000082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P08AtanMagnitude q11EdgeS005G000082P08AtanReduced q11EdgeS005G000082P08AtanShifted q11EdgeS005G000082P08AtanPositive
    q11EdgeS005G000082P08AtanReduced_exact q11EdgeS005G000082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P08AtanMagnitude = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (155413568475526759711 : Int) * 1 ≤ (1 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P08AtanShifted.lo = N3.frac (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63e31de8e4ced6d3
  have hBridge10 : q11EdgeS005G000082P08AtanShifted.hi = N3.frac (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_824bb926a8280a91
  have hBridge11 : q11EdgeS005G000082P08AtanPositive.lo = N3.frac (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c9bbf2ad3edb7c7
  have hBridge12 : q11EdgeS005G000082P08AtanPositive.hi = N3.frac (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_517cd72f3e68862a
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G000082P08AtanShifted.lo = q11EdgeS005G000082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G000082P08AtanShifted.hi = q11EdgeS005G000082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G000082P08AtanValue_exact : atanI q11EdgeS005G000082P08AtanArgument = q11EdgeS005G000082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P08AtanArgument q11EdgeS005G000082P08AtanMagnitude q11EdgeS005G000082P08AtanPositive q11EdgeS005G000082P08AtanValue
    q11EdgeS005G000082P08AtanMagnitude_exact q11EdgeS005G000082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P08AtanArgument = N3.frac (155413568475526759711) (490973901787500000000) := by simp only [q11EdgeS005G000082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 490973901787500000000 ≤ (155413568475526759711 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P08AtanPositive.lo = N3.frac (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c9bbf2ad3edb7c7
  have hBridge10 : q11EdgeS005G000082P08AtanPositive.hi = N3.frac (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_517cd72f3e68862a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (337068999752 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4820358419696488061336199340623957996090232204827489894804552791031522461900506591348089371342710127510196527924777229375962947140691309072568045324336282116075137647062810624 rfl
  have hInt13 : (4520259930587574203775836375562212907367700549528515389548190425680928788435462599319358748529926456576752646932983761002738209558943623832895419519093345181353449030317347149 : Int) * 1099511627776 < ((337068999752 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9924629573571682992138213648735962385069631891573495449422933176557512224004349941123600759539325148375972540727817110485056184970249443936150307202007909883924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P08AtanPositive.lo) = N3.frac (337068999752) 1099511627776 := root129_rdn_cert (337068999752 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((337068999754 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4820823116590755115425306985540247211171776898788034370785799204377023502617711828601113085389032696859572344366593851599485724733265737347025992192479860727606546583789764607 rfl
  have hInt17 : (4520259930600985114872782484615349223141323949834685730894451919044390795309618208764566833482941000661595754858933227232946273713815070340594125911498761862670530205584879283 : Int) * 1099511627776 ≤ (337068999754 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9924164876677415938049106003819673169988087197612950973441686763212011183287144703870577045493002579026596724286000488261533407377675015661692360333864331272393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G000082P08AtanPositive.hi) = N3.frac (337068999754) 1099511627776 := root129_rup_cert (337068999754 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P08AtanValue.lo = N3.frac (42133624969) (137438953472) := by simp only [q11EdgeS005G000082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P08AtanValue.hi = N3.frac (168534499877) (549755813888) := by simp only [q11EdgeS005G000082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (337068999752 : Int) * 137438953472 = (42133624969 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P08AtanPositive.lo) = q11EdgeS005G000082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (337068999754 : Int) * 549755813888 = (168534499877 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P08AtanPositive.hi) = q11EdgeS005G000082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P08 : EV := ⟨⟨((30587292165 : Rat) / 1099511627776), ((30587292169 : Rat) / 1099511627776)⟩, ⟨((62557886147 : Rat) / 549755813888), ((15639471537 : Rat) / 137438953472)⟩, ⟨((42133624969 : Rat) / 137438953472), ((168534499877 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G000082P08AtU_exact : edge q11EdgeS005G000082P08U q11EdgeS005G000082Y = q11EdgeS005G000082P08 := by
  refine q11Edge082_exact q11EdgeS005G000082P08U q11EdgeS005G000082Y q11EdgeS005G000082P08LogArgument q11EdgeS005G000082P08AtanArgument q11EdgeS005G000082P08LogValue q11EdgeS005G000082P08AtanValue q11EdgeS005G000082P08
    q11EdgeS005G000082P08LogArgument_exact q11EdgeS005G000082P08AtanArgument_exact q11EdgeS005G000082P08LogValue_exact q11EdgeS005G000082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P08U = N3.frac (155413568475526759711) (459594294761086445000) := by simp only [q11EdgeS005G000082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (155413568475526759711 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P08LogValue.lo = N3.frac (62557886147) (274877906944) := by simp only [q11EdgeS005G000082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P08LogValue.hi = N3.frac (15639471537) (68719476736) := by simp only [q11EdgeS005G000082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (62557886147 : Int) * (549755813888 : Int) = (62557886147 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.lo) = N3.frac (62557886147) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (15639471537 : Int) * (137438953472 : Int) = (15639471537 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.hi) = N3.frac (15639471537) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P08AtanValue.lo = N3.frac (42133624969) (137438953472) := by simp only [q11EdgeS005G000082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P08AtanValue.hi = N3.frac (168534499877) (549755813888) := by simp only [q11EdgeS005G000082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((62557886147 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-487197927741 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.lo) - (1 : Rat)) = N3.frac (-487197927741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (155413568475526759711 : Int) * (-487197927741 : Int) * (252664635574662453082099548160000 : Int) = (-75717168504110641804591648042851 : Int) * 459594294761086445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.lo) - (1 : Rat))) = N3.frac (-75717168504110641804591648042851) (252664635574662453082099548160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (42133624969 : Int) * (394788493085410082940780544 : Int) = (129290689046757273325546875 : Int) * 91918858952217289 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P08AtanValue.lo) = N3.frac (129290689046757273325546875) (394788493085410082940780544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-75717168504110641804591648042851 : Int) * 394788493085410082940780544 + (129290689046757273325546875 : Int) * 252664635574662453082099548160000) * (252664635574662453082099548160000 : Int) = (7028872485814013123758351957149 : Int) * 252664635574662453082099548160000 * 394788493085410082940780544 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P08AtanValue.lo)) = N3.frac (7028872485814013123758351957149) (252664635574662453082099548160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((15639471537 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-121799481935 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.hi) - (1 : Rat)) = N3.frac (-121799481935) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (12633231778733122654104977408000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (155413568475526759711 : Int) * (-121799481935 : Int) * (12633231778733122654104977408000 : Int) = (-3785858425197761411805806064157 : Int) * 459594294761086445000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.hi) - (1 : Rat))) = N3.frac (-3785858425197761411805806064157) (12633231778733122654104977408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (168534499877 : Int) * (1579153972341640331763122176 : Int) = (517162756190097680188359375 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P08AtanValue.hi) = N3.frac (517162756190097680188359375) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12633231778733122654104977408000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (12633231778733122654104977408000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3785858425197761411805806064157 : Int) * 1579153972341640331763122176 + (517162756190097680188359375 : Int) * 12633231778733122654104977408000) * (12633231778733122654104977408000 : Int) = (351443624323020029701068935843 : Int) * 12633231778733122654104977408000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P08AtanValue.hi)) = N3.frac (351443624323020029701068935843) (12633231778733122654104977408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (252664635574662453082099548160000 : Nat) := by decide +kernel
  have hInt79 : (30587292165 : Int) * 252664635574662453082099548160000 ≤ (7028872485814013123758351957149 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7028872485814013123758351957149 : Int) * 1099511627776 < ((30587292165 : Int)+1) * 252664635574662453082099548160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P08AtanValue.lo))) = N3.frac (30587292165) 1099511627776 := root129_rdn_cert (30587292165 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12633231778733122654104977408000 : Nat) := by decide +kernel
  have hInt83 : ((30587292169 : Int)-1) * 12633231778733122654104977408000 < (351443624323020029701068935843 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (351443624323020029701068935843 : Int) * 1099511627776 ≤ (30587292169 : Int) * 12633231778733122654104977408000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P08AtanValue.hi))) = N3.frac (30587292169) 1099511627776 := root129_rup_cert (30587292169 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P08.g.lo = N3.frac (30587292165) (1099511627776) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (30587292165 : Int) * 1099511627776 = (30587292165 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P08AtanValue.lo))) = q11EdgeS005G000082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P08.g.hi = N3.frac (30587292169) (1099511627776) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (30587292169 : Int) * 1099511627776 = (30587292169 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P08AtanValue.hi))) = q11EdgeS005G000082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P08.l.lo = N3.frac (62557886147) (549755813888) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (62557886147 : Int) * 549755813888 = (62557886147 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.lo) = q11EdgeS005G000082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P08.l.hi = N3.frac (15639471537) (137438953472) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (15639471537 : Int) * 137438953472 = (15639471537 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P08LogValue.hi) = q11EdgeS005G000082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P08.a.lo = N3.frac (42133624969) (137438953472) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (42133624969 : Int) * 137438953472 = (42133624969 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P08AtanValue.lo = q11EdgeS005G000082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P08.a.hi = N3.frac (168534499877) (549755813888) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (168534499877 : Int) * 549755813888 = (168534499877 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P08AtanValue.hi = q11EdgeS005G000082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P08_exact : edge (q11EdgeS005G000082X - pinnedEdge 8) q11EdgeS005G000082Y = q11EdgeS005G000082P08 := by
  rw [q11EdgeS005G000082P08U_exact]
  exact q11EdgeS005G000082P08AtU_exact

end Li2Lean.P0.Q11Data
end
