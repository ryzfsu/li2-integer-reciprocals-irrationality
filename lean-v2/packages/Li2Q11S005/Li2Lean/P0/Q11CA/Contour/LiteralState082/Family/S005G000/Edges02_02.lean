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

def q11EdgeS005G000082P02U : Rat := ((500109289546341593461 : Rat) / 459594294761086445000)
def q11EdgeS005G000082P02LogArgument : Rat := ((491164673726988228707460905203504597958521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082P02AtanArgument : Rat := ((500109289546341593461 : Rat) / 490973901787500000000)
theorem q11EdgeS005G000082P02U_exact : q11EdgeS005G000082X - pinnedEdge 2 = q11EdgeS005G000082P02U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (16 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (500109289546341593461 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 2) = N3.frac (500109289546341593461) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P02U = N3.frac (500109289546341593461) (459594294761086445000) := by simp only [q11EdgeS005G000082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (500109289546341593461 : Int) * 459594294761086445000 = (500109289546341593461 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 2) = q11EdgeS005G000082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P02LogArgument_exact : q11EdgeS005G000082P02U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P02LogArgument := by
  have hBridge1 : q11EdgeS005G000082P02U = N3.frac (500109289546341593461) (459594294761086445000) := by simp only [q11EdgeS005G000082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (500109289546341593461 : Int) * (500109289546341593461 : Int) * (211226915776940411304742236762738025000000 : Int) = (250109301490546533012304655203504597958521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P02U * q11EdgeS005G000082P02U) = N3.frac (250109301490546533012304655203504597958521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02U ^ 2) = (q11EdgeS005G000082P02U * q11EdgeS005G000082P02U) := pow_two q11EdgeS005G000082P02U
  have hBridge8 : (q11EdgeS005G000082P02U ^ 2) = N3.frac (250109301490546533012304655203504597958521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((250109301490546533012304655203504597958521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (491164673726988228707460905203504597958521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P02U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (491164673726988228707460905203504597958521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P02LogArgument = N3.frac (491164673726988228707460905203504597958521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (491164673726988228707460905203504597958521 : Int) * 211226915776940411304742236762738025000000 = (491164673726988228707460905203504597958521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P02U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P02AtanArgument_exact : q11EdgeS005G000082P02U / q11EdgeS005G000082Y = q11EdgeS005G000082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P02U = N3.frac (500109289546341593461) (459594294761086445000) := by simp only [q11EdgeS005G000082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (500109289546341593461 : Int) * 91918858952217289 * (490973901787500000000 : Int) = (500109289546341593461 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P02U / q11EdgeS005G000082Y) = N3.frac (500109289546341593461) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P02AtanArgument = N3.frac (500109289546341593461) (490973901787500000000) := by simp only [q11EdgeS005G000082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (500109289546341593461 : Int) * 490973901787500000000 = (500109289546341593461 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P02U / q11EdgeS005G000082Y) = q11EdgeS005G000082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P02LogK : Int := 1
def q11EdgeS005G000082P02LogDown : Rat := ((639171939723 : Rat) / 549755813888)
def q11EdgeS005G000082P02LogUp : Rat := ((1278343879447 : Rat) / 1099511627776)
def q11EdgeS005G000082P02LogY : Rat := ((89416125835 : Rat) / 1188927753611)
theorem q11EdgeS005G000082P02LogK_exact : logRed q11EdgeS005G000082P02LogArgument = q11EdgeS005G000082P02LogK := by
  have hBridge1 : q11EdgeS005G000082P02LogArgument = N3.frac (491164673726988228707460905203504597958521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (52893253366004768276571951466879560383881 : Int) * 491164673726988228707460905203504597958521 + (-122992363148015094054509663592038027264547 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P02LogArgument.num = (491164673726988228707460905203504597958521 : Int) ∧ q11EdgeS005G000082P02LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (52893253366004768276571951466879560383881) (-122992363148015094054509663592038027264547) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 491164673726988228707460905203504597958521 := by decide +kernel
  have hInt6 : (491164673726988228707460905203504597958521 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 491164673726988228707460905203504597958521 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (491164673726988228707460905203504597958521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (491164673726988228707460905203504597958521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P02LogArgument / pow2z (1 : Int)) = N3.frac (491164673726988228707460905203504597958521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (491164673726988228707460905203504597958521 : Int) * 3 ≤ (4 : Int) * 422453831553880822609484473525476050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (422453831553880822609484473525476050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 422453831553880822609484473525476050000000 ≤ (491164673726988228707460905203504597958521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 491164673726988228707460905203504597958521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G000082P02LogDown_exact : rdn (q11EdgeS005G000082P02LogArgument / pow2z q11EdgeS005G000082P02LogK) = q11EdgeS005G000082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogArgument = N3.frac (491164673726988228707460905203504597958521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (422453831553880822609484473525476050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (491164673726988228707460905203504597958521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (491164673726988228707460905203504597958521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P02LogArgument / pow2z q11EdgeS005G000082P02LogK) = N3.frac (491164673726988228707460905203504597958521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (422453831553880822609484473525476050000000 : Nat) := by decide +kernel
  have hInt17 : (1278343879446 : Int) * 422453831553880822609484473525476050000000 ≤ (491164673726988228707460905203504597958521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (491164673726988228707460905203504597958521 : Int) * 1099511627776 < ((1278343879446 : Int)+1) * 422453831553880822609484473525476050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P02LogArgument / pow2z q11EdgeS005G000082P02LogK)) = N3.frac (1278343879446) 1099511627776 := root129_rdn_cert (1278343879446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P02LogDown = N3.frac (639171939723) (549755813888) := by simp only [q11EdgeS005G000082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1278343879446 : Int) * 549755813888 = (639171939723 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P02LogArgument / pow2z q11EdgeS005G000082P02LogK)) = q11EdgeS005G000082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P02LogUp_exact : rup (q11EdgeS005G000082P02LogArgument / pow2z q11EdgeS005G000082P02LogK) = q11EdgeS005G000082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogArgument = N3.frac (491164673726988228707460905203504597958521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (422453831553880822609484473525476050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (491164673726988228707460905203504597958521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (491164673726988228707460905203504597958521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P02LogArgument / pow2z q11EdgeS005G000082P02LogK) = N3.frac (491164673726988228707460905203504597958521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (422453831553880822609484473525476050000000 : Nat) := by decide +kernel
  have hInt17 : ((1278343879447 : Int)-1) * 422453831553880822609484473525476050000000 < (491164673726988228707460905203504597958521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (491164673726988228707460905203504597958521 : Int) * 1099511627776 ≤ (1278343879447 : Int) * 422453831553880822609484473525476050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P02LogArgument / pow2z q11EdgeS005G000082P02LogK)) = N3.frac (1278343879447) 1099511627776 := root129_rup_cert (1278343879447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P02LogUp = N3.frac (1278343879447) (1099511627776) := by simp only [q11EdgeS005G000082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1278343879447 : Int) * 1099511627776 = (1278343879447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P02LogArgument / pow2z q11EdgeS005G000082P02LogK)) = q11EdgeS005G000082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P02LogY_exact : logCoordinate q11EdgeS005G000082P02LogDown = q11EdgeS005G000082P02LogY := by
  have hBridge1 : q11EdgeS005G000082P02LogDown = N3.frac (639171939723) (549755813888) := by simp only [q11EdgeS005G000082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((639171939723 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89416125835 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P02LogDown - (1 : Rat)) = N3.frac (89416125835) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((639171939723 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188927753611 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P02LogDown + (1 : Rat)) = N3.frac (1188927753611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89416125835 : Int) * 549755813888 * (1188927753611 : Int) = (89416125835 : Int) * 549755813888 * (1188927753611 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P02LogDown - (1 : Rat)) / (q11EdgeS005G000082P02LogDown + (1 : Rat))) = N3.frac (89416125835) (1188927753611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P02LogDown = ((q11EdgeS005G000082P02LogDown - (1 : Rat)) / (q11EdgeS005G000082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P02LogDown = N3.frac (89416125835) (1188927753611) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (89416125835 : Int) * 1188927753611 = (89416125835 : Int) * 1188927753611 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P02LogDown = q11EdgeS005G000082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P02LogH0 : Rat := ((3918399484069513949372619260233868373767983271642784259328894960469714176978911425933575877563060382505345837502131303229468 : Rat) / 3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493)
def q11EdgeS005G000082P02LogH1 : Rat := ((925407523993376435508753388348277319092966256874517066794646407124872201495014632649520954545261671 : Rat) / 2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933)
def q11EdgeS005G000082P02LogH2 : Rat := ((1965281695483958539143375100636508692805706566576888732983089447692433444448 : Rat) / 9786694449748639675159519048009843374346363594443388593434766955032723002865)
def q11EdgeS005G000082P02LogH3 : Rat := ((198688269476201537753891776335006832692353249837759 : Rat) / 1384698095666727022464122447652816473531467966741413)
def q11EdgeS005G000082P02LogH4 : Rat := ((15620998428405550948957556 : Rat) / 139941371127343373630392779)
def q11EdgeS005G000082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P02LogP1 : Rat := ((7995243559340554447225 : Rat) / 1413549203306498723539321)
def q11EdgeS005G000082P02LogP2 : Rat := ((63923919573176617982444950679074725310200625 : Rat) / 1998121350168437261852990544953559124865033141041)
def q11EdgeS005G000082P02LogP3 : Rat := ((511087306255243959188245088063251408548580505481508465500724515625 : Rat) / 2824442842640300050551087748343389141225501758858120806186079929302373161)
def q11EdgeS005G000082P02LogP4 : Rat := ((4086267493597952729738944300129971874478917854318459226001307591311933329630677750390625 : Rat) / 3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681)
def q11EdgeS005G000082P02LogP5 : Rat := ((32670703859931701865527499185341846486964551523397726416284685805839115967453531800233683439920760824697265625 : Rat) / 5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601)
def q11EdgeS005G000082P02LogP6 : Rat := ((261210234615241531013737736554050364106170838381798330937265031272993527941877247573198840830973967643748192313649571797890869140625 : Rat) / 7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921)
theorem q11EdgeS005G000082P02LogH6_exact : hsum (q11EdgeS005G000082P02LogY ^ 2) 6 0 = q11EdgeS005G000082P02LogH6 := by
  have hBridge1 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge8 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P02LogH5_exact : hsum (q11EdgeS005G000082P02LogY ^ 2) 5 1 = q11EdgeS005G000082P02LogH5 := by
  have hBridge1 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge8 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7995243559340554447225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1413549203306498723539321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH6)) = q11EdgeS005G000082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 5 0 q11EdgeS005G000082P02LogH6 q11EdgeS005G000082P02LogH5 q11EdgeS005G000082P02LogH6_exact hBridge32
theorem q11EdgeS005G000082P02LogH4_exact : hsum (q11EdgeS005G000082P02LogY ^ 2) 4 2 = q11EdgeS005G000082P02LogH4 := by
  have hBridge1 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge8 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogH4 = N3.frac (15620998428405550948957556) (139941371127343373630392779) := by simp only [q11EdgeS005G000082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15549041236371485958932531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7995243559340554447225 : Int) * (1 : Int) * (15549041236371485958932531 : Int) = (7995243559340554447225 : Int) * 1413549203306498723539321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH5) = N3.frac (7995243559340554447225) (15549041236371485958932531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15549041236371485958932531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (139941371127343373630392779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15549041236371485958932531 + (7995243559340554447225 : Int) * 9) * (139941371127343373630392779 : Int) = (15620998428405550948957556 : Int) * 9 * 15549041236371485958932531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH5)) = N3.frac (15620998428405550948957556) (139941371127343373630392779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139941371127343373630392779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139941371127343373630392779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15620998428405550948957556 : Int) * 139941371127343373630392779 = (15620998428405550948957556 : Int) * 139941371127343373630392779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH5)) = q11EdgeS005G000082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 4 1 q11EdgeS005G000082P02LogH5 q11EdgeS005G000082P02LogH4 q11EdgeS005G000082P02LogH5_exact hBridge32
theorem q11EdgeS005G000082P02LogH3_exact : hsum (q11EdgeS005G000082P02LogY ^ 2) 3 3 = q11EdgeS005G000082P02LogH3 := by
  have hBridge1 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge8 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogH3 = N3.frac (198688269476201537753891776335006832692353249837759) (1384698095666727022464122447652816473531467966741413) := by simp only [q11EdgeS005G000082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P02LogH4 = N3.frac (15620998428405550948957556) (139941371127343373630392779) := by simp only [q11EdgeS005G000082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (139941371127343373630392779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (197814013666675288923446063950402353361638280963059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7995243559340554447225 : Int) * (15620998428405550948957556 : Int) * (197814013666675288923446063950402353361638280963059 : Int) = (124893687075178404349387483514925618673566982100 : Int) * 1413549203306498723539321 * 139941371127343373630392779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH4) = N3.frac (124893687075178404349387483514925618673566982100) (197814013666675288923446063950402353361638280963059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (197814013666675288923446063950402353361638280963059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1384698095666727022464122447652816473531467966741413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 197814013666675288923446063950402353361638280963059 + (124893687075178404349387483514925618673566982100 : Int) * 7) * (1384698095666727022464122447652816473531467966741413 : Int) = (198688269476201537753891776335006832692353249837759 : Int) * 7 * 197814013666675288923446063950402353361638280963059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH4)) = N3.frac (198688269476201537753891776335006832692353249837759) (1384698095666727022464122447652816473531467966741413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1384698095666727022464122447652816473531467966741413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1384698095666727022464122447652816473531467966741413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (198688269476201537753891776335006832692353249837759 : Int) * 1384698095666727022464122447652816473531467966741413 = (198688269476201537753891776335006832692353249837759 : Int) * 1384698095666727022464122447652816473531467966741413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH4)) = q11EdgeS005G000082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 3 2 q11EdgeS005G000082P02LogH4 q11EdgeS005G000082P02LogH3 q11EdgeS005G000082P02LogH4_exact hBridge32
theorem q11EdgeS005G000082P02LogH2_exact : hsum (q11EdgeS005G000082P02LogY ^ 2) 2 4 = q11EdgeS005G000082P02LogH2 := by
  have hBridge1 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge8 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogH2 = N3.frac (1965281695483958539143375100636508692805706566576888732983089447692433444448) (9786694449748639675159519048009843374346363594443388593434766955032723002865) := by simp only [q11EdgeS005G000082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P02LogH3 = N3.frac (198688269476201537753891776335006832692353249837759) (1384698095666727022464122447652816473531467966741413) := by simp only [q11EdgeS005G000082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1384698095666727022464122447652816473531467966741413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1957338889949727935031903809601968674869272718888677718686953391006544600573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7995243559340554447225 : Int) * (198688269476201537753891776335006832692353249837759 : Int) * (1957338889949727935031903809601968674869272718888677718686953391006544600573 : Int) = (1588561106846120822294258206908003587286769537642202859227211337177768775 : Int) * 1413549203306498723539321 * 1384698095666727022464122447652816473531467966741413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH3) = N3.frac (1588561106846120822294258206908003587286769537642202859227211337177768775) (1957338889949727935031903809601968674869272718888677718686953391006544600573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1957338889949727935031903809601968674869272718888677718686953391006544600573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9786694449748639675159519048009843374346363594443388593434766955032723002865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1957338889949727935031903809601968674869272718888677718686953391006544600573 + (1588561106846120822294258206908003587286769537642202859227211337177768775 : Int) * 5) * (9786694449748639675159519048009843374346363594443388593434766955032723002865 : Int) = (1965281695483958539143375100636508692805706566576888732983089447692433444448 : Int) * 5 * 1957338889949727935031903809601968674869272718888677718686953391006544600573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH3)) = N3.frac (1965281695483958539143375100636508692805706566576888732983089447692433444448) (9786694449748639675159519048009843374346363594443388593434766955032723002865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9786694449748639675159519048009843374346363594443388593434766955032723002865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9786694449748639675159519048009843374346363594443388593434766955032723002865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1965281695483958539143375100636508692805706566576888732983089447692433444448 : Int) * 9786694449748639675159519048009843374346363594443388593434766955032723002865 = (1965281695483958539143375100636508692805706566576888732983089447692433444448 : Int) * 9786694449748639675159519048009843374346363594443388593434766955032723002865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH3)) = q11EdgeS005G000082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 2 3 q11EdgeS005G000082P02LogH3 q11EdgeS005G000082P02LogH2 q11EdgeS005G000082P02LogH3_exact hBridge32
theorem q11EdgeS005G000082P02LogH1_exact : hsum (q11EdgeS005G000082P02LogY ^ 2) 1 5 = q11EdgeS005G000082P02LogH1 := by
  have hBridge1 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge8 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogH1 = N3.frac (925407523993376435508753388348277319092966256874517066794646407124872201495014632649520954545261671) (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933) := by simp only [q11EdgeS005G000082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P02LogH2 = N3.frac (1965281695483958539143375100636508692805706566576888732983089447692433444448) (9786694449748639675159519048009843374346363594443388593434766955032723002865) := by simp only [q11EdgeS005G000082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9786694449748639675159519048009843374346363594443388593434766955032723002865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7995243559340554447225 : Int) * (1965281695483958539143375100636508692805706566576888732983089447692433444448 : Int) * (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 : Int) = (3142581163621600863871213886007562711764086005680045810949772353101036512378136706784218277051360 : Int) * 1413549203306498723539321 * 9786694449748639675159519048009843374346363594443388593434766955032723002865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH2) = N3.frac (3142581163621600863871213886007562711764086005680045810949772353101036512378136706784218277051360) (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 + (3142581163621600863871213886007562711764086005680045810949772353101036512378136706784218277051360 : Int) * 3) * (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 : Int) = (925407523993376435508753388348277319092966256874517066794646407124872201495014632649520954545261671 : Int) * 3 * 2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH2)) = N3.frac (925407523993376435508753388348277319092966256874517066794646407124872201495014632649520954545261671) (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (925407523993376435508753388348277319092966256874517066794646407124872201495014632649520954545261671 : Int) * 2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 = (925407523993376435508753388348277319092966256874517066794646407124872201495014632649520954545261671 : Int) * 2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH2)) = q11EdgeS005G000082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 1 4 q11EdgeS005G000082P02LogH2 q11EdgeS005G000082P02LogH1 q11EdgeS005G000082P02LogH2_exact hBridge32
theorem q11EdgeS005G000082P02LogH0_exact : hsum (q11EdgeS005G000082P02LogY ^ 2) 0 6 = q11EdgeS005G000082P02LogH0 := by
  have hBridge1 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge8 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P02LogH0 = N3.frac (3918399484069513949372619260233868373767983271642784259328894960469714176978911425933575877563060382505345837502131303229468) (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493) := by simp only [q11EdgeS005G000082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P02LogH1 = N3.frac (925407523993376435508753388348277319092966256874517066794646407124872201495014632649520954545261671) (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933) := by simp only [q11EdgeS005G000082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7995243559340554447225 : Int) * (925407523993376435508753388348277319092966256874517066794646407124872201495014632649520954545261671 : Int) * (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 : Int) = (7398858545973332552455159652867014256041619525665032111520947978118705387468909066430737043078779194868543028610384812975 : Int) * 1413549203306498723539321 * 2766794828489264503934646523386809269143606512606511062951089904315313494947909487828210208804630933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH1) = N3.frac (7398858545973332552455159652867014256041619525665032111520947978118705387468909066430737043078779194868543028610384812975) (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 + (7398858545973332552455159652867014256041619525665032111520947978118705387468909066430737043078779194868543028610384812975 : Int) * 1) * (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 : Int) = (3918399484069513949372619260233868373767983271642784259328894960469714176978911425933575877563060382505345837502131303229468 : Int) * 1 * 3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH1)) = N3.frac (3918399484069513949372619260233868373767983271642784259328894960469714176978911425933575877563060382505345837502131303229468) (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3918399484069513949372619260233868373767983271642784259328894960469714176978911425933575877563060382505345837502131303229468 : Int) * 3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 = (3918399484069513949372619260233868373767983271642784259328894960469714176978911425933575877563060382505345837502131303229468 : Int) * 3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P02LogY ^ 2) * q11EdgeS005G000082P02LogH1)) = q11EdgeS005G000082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 0 5 q11EdgeS005G000082P02LogH1 q11EdgeS005G000082P02LogH0 q11EdgeS005G000082P02LogH1_exact hBridge32
theorem q11EdgeS005G000082P02LogP0_exact : (q11EdgeS005G000082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P02LogP0 := by
  have hBridge1 : q11EdgeS005G000082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P02LogP1_exact : (q11EdgeS005G000082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P02LogP1 := by
  have hBridge1 : q11EdgeS005G000082P02LogP1 = N3.frac (7995243559340554447225) (1413549203306498723539321) := by simp only [q11EdgeS005G000082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge10 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7995243559340554447225 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1 * 1413549203306498723539321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P02LogP0 * (q11EdgeS005G000082P02LogY ^ 2)) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7995243559340554447225 : Int) * 1413549203306498723539321 = (7995243559340554447225 : Int) * 1413549203306498723539321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P02LogP0 * (q11EdgeS005G000082P02LogY ^ 2)) = q11EdgeS005G000082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 0 q11EdgeS005G000082P02LogP0 q11EdgeS005G000082P02LogP1 q11EdgeS005G000082P02LogP0_exact hBridge19
theorem q11EdgeS005G000082P02LogP2_exact : (q11EdgeS005G000082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P02LogP2 := by
  have hBridge1 : q11EdgeS005G000082P02LogP2 = N3.frac (63923919573176617982444950679074725310200625) (1998121350168437261852990544953559124865033141041) := by simp only [q11EdgeS005G000082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P02LogP1 = N3.frac (7995243559340554447225) (1413549203306498723539321) := by simp only [q11EdgeS005G000082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge10 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge9.trans hBridge8
  have hInt11 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1998121350168437261852990544953559124865033141041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7995243559340554447225 : Int) * (7995243559340554447225 : Int) * (1998121350168437261852990544953559124865033141041 : Int) = (63923919573176617982444950679074725310200625 : Int) * 1413549203306498723539321 * 1413549203306498723539321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P02LogP1 * (q11EdgeS005G000082P02LogY ^ 2)) = N3.frac (63923919573176617982444950679074725310200625) (1998121350168437261852990544953559124865033141041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1998121350168437261852990544953559124865033141041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1998121350168437261852990544953559124865033141041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63923919573176617982444950679074725310200625 : Int) * 1998121350168437261852990544953559124865033141041 = (63923919573176617982444950679074725310200625 : Int) * 1998121350168437261852990544953559124865033141041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P02LogP1 * (q11EdgeS005G000082P02LogY ^ 2)) = q11EdgeS005G000082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 1 q11EdgeS005G000082P02LogP1 q11EdgeS005G000082P02LogP2 q11EdgeS005G000082P02LogP1_exact hBridge19
theorem q11EdgeS005G000082P02LogP3_exact : (q11EdgeS005G000082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P02LogP3 := by
  have hBridge1 : q11EdgeS005G000082P02LogP3 = N3.frac (511087306255243959188245088063251408548580505481508465500724515625) (2824442842640300050551087748343389141225501758858120806186079929302373161) := by simp only [q11EdgeS005G000082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P02LogP2 = N3.frac (63923919573176617982444950679074725310200625) (1998121350168437261852990544953559124865033141041) := by simp only [q11EdgeS005G000082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge10 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge9.trans hBridge8
  have hInt11 : (1998121350168437261852990544953559124865033141041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2824442842640300050551087748343389141225501758858120806186079929302373161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63923919573176617982444950679074725310200625 : Int) * (7995243559340554447225 : Int) * (2824442842640300050551087748343389141225501758858120806186079929302373161 : Int) = (511087306255243959188245088063251408548580505481508465500724515625 : Int) * 1998121350168437261852990544953559124865033141041 * 1413549203306498723539321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P02LogP2 * (q11EdgeS005G000082P02LogY ^ 2)) = N3.frac (511087306255243959188245088063251408548580505481508465500724515625) (2824442842640300050551087748343389141225501758858120806186079929302373161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2824442842640300050551087748343389141225501758858120806186079929302373161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2824442842640300050551087748343389141225501758858120806186079929302373161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (511087306255243959188245088063251408548580505481508465500724515625 : Int) * 2824442842640300050551087748343389141225501758858120806186079929302373161 = (511087306255243959188245088063251408548580505481508465500724515625 : Int) * 2824442842640300050551087748343389141225501758858120806186079929302373161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P02LogP2 * (q11EdgeS005G000082P02LogY ^ 2)) = q11EdgeS005G000082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 2 q11EdgeS005G000082P02LogP2 q11EdgeS005G000082P02LogP3 q11EdgeS005G000082P02LogP2_exact hBridge19
theorem q11EdgeS005G000082P02LogP4_exact : (q11EdgeS005G000082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P02LogP4 := by
  have hBridge1 : q11EdgeS005G000082P02LogP4 = N3.frac (4086267493597952729738944300129971874478917854318459226001307591311933329630677750390625) (3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681) := by simp only [q11EdgeS005G000082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P02LogP3 = N3.frac (511087306255243959188245088063251408548580505481508465500724515625) (2824442842640300050551087748343389141225501758858120806186079929302373161) := by simp only [q11EdgeS005G000082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge10 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge9.trans hBridge8
  have hInt11 : (2824442842640300050551087748343389141225501758858120806186079929302373161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (511087306255243959188245088063251408548580505481508465500724515625 : Int) * (7995243559340554447225 : Int) * (3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681 : Int) = (4086267493597952729738944300129971874478917854318459226001307591311933329630677750390625 : Int) * 2824442842640300050551087748343389141225501758858120806186079929302373161 * 1413549203306498723539321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P02LogP3 * (q11EdgeS005G000082P02LogY ^ 2)) = N3.frac (4086267493597952729738944300129971874478917854318459226001307591311933329630677750390625) (3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4086267493597952729738944300129971874478917854318459226001307591311933329630677750390625 : Int) * 3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681 = (4086267493597952729738944300129971874478917854318459226001307591311933329630677750390625 : Int) * 3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P02LogP3 * (q11EdgeS005G000082P02LogY ^ 2)) = q11EdgeS005G000082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 3 q11EdgeS005G000082P02LogP3 q11EdgeS005G000082P02LogP4 q11EdgeS005G000082P02LogP3_exact hBridge19
theorem q11EdgeS005G000082P02LogP5_exact : (q11EdgeS005G000082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P02LogP5 := by
  have hBridge1 : q11EdgeS005G000082P02LogP5 = N3.frac (32670703859931701865527499185341846486964551523397726416284685805839115967453531800233683439920760824697265625) (5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601) := by simp only [q11EdgeS005G000082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P02LogP4 = N3.frac (4086267493597952729738944300129971874478917854318459226001307591311933329630677750390625) (3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681) := by simp only [q11EdgeS005G000082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge10 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge9.trans hBridge8
  have hInt11 : (3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4086267493597952729738944300129971874478917854318459226001307591311933329630677750390625 : Int) * (7995243559340554447225 : Int) * (5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601 : Int) = (32670703859931701865527499185341846486964551523397726416284685805839115967453531800233683439920760824697265625 : Int) * 3992488929998938678116373049620215395589619787310982774821197553124550497760331151267258598563681 * 1413549203306498723539321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P02LogP4 * (q11EdgeS005G000082P02LogY ^ 2)) = N3.frac (32670703859931701865527499185341846486964551523397726416284685805839115967453531800233683439920760824697265625) (5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32670703859931701865527499185341846486964551523397726416284685805839115967453531800233683439920760824697265625 : Int) * 5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601 = (32670703859931701865527499185341846486964551523397726416284685805839115967453531800233683439920760824697265625 : Int) * 5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P02LogP4 * (q11EdgeS005G000082P02LogY ^ 2)) = q11EdgeS005G000082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 4 q11EdgeS005G000082P02LogP4 q11EdgeS005G000082P02LogP5 q11EdgeS005G000082P02LogP4_exact hBridge19
theorem q11EdgeS005G000082P02LogP6_exact : (q11EdgeS005G000082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P02LogP6 := by
  have hBridge1 : q11EdgeS005G000082P02LogP6 = N3.frac (261210234615241531013737736554050364106170838381798330937265031272993527941877247573198840830973967643748192313649571797890869140625) (7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921) := by simp only [q11EdgeS005G000082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P02LogP5 = N3.frac (32670703859931701865527499185341846486964551523397726416284685805839115967453531800233683439920760824697265625) (5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601) := by simp only [q11EdgeS005G000082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge10 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge9.trans hBridge8
  have hInt11 : (5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32670703859931701865527499185341846486964551523397726416284685805839115967453531800233683439920760824697265625 : Int) * (7995243559340554447225 : Int) * (7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921 : Int) = (261210234615241531013737736554050364106170838381798330937265031272993527941877247573198840830973967643748192313649571797890869140625 : Int) * 5643579546210015320086816883955268917044648848653851698726369426394798660305111856951147388917722371299390035315326000601 * 1413549203306498723539321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P02LogP5 * (q11EdgeS005G000082P02LogY ^ 2)) = N3.frac (261210234615241531013737736554050364106170838381798330937265031272993527941877247573198840830973967643748192313649571797890869140625) (7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (261210234615241531013737736554050364106170838381798330937265031272993527941877247573198840830973967643748192313649571797890869140625 : Int) * 7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921 = (261210234615241531013737736554050364106170838381798330937265031272993527941877247573198840830973967643748192313649571797890869140625 : Int) * 7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P02LogP5 * (q11EdgeS005G000082P02LogY ^ 2)) = q11EdgeS005G000082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02LogY ^ 2) 5 q11EdgeS005G000082P02LogP5 q11EdgeS005G000082P02LogP6 q11EdgeS005G000082P02LogP5_exact hBridge19
def q11EdgeS005G000082P02LogPositive : QI := ⟨((927819005933 : Rat) / 1099511627776), ((463909502967 : Rat) / 549755813888)⟩
theorem q11EdgeS005G000082P02LogPositive_exact : logPos q11EdgeS005G000082P02LogArgument q11EdgeS005G000082P02LogK = q11EdgeS005G000082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P02LogArgument q11EdgeS005G000082P02LogK q11EdgeS005G000082P02LogDown q11EdgeS005G000082P02LogUp q11EdgeS005G000082P02LogY q11EdgeS005G000082P02LogH0 q11EdgeS005G000082P02LogP6 q11EdgeS005G000082P02LogPositive
    q11EdgeS005G000082P02LogDown_exact q11EdgeS005G000082P02LogUp_exact q11EdgeS005G000082P02LogY_exact q11EdgeS005G000082P02LogH0_exact q11EdgeS005G000082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P02LogDown = N3.frac (639171939723) (549755813888) := by simp only [q11EdgeS005G000082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P02LogUp = N3.frac (1278343879447) (1099511627776) := by simp only [q11EdgeS005G000082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P02LogY = N3.frac (89416125835) (1188927753611) := by simp only [q11EdgeS005G000082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P02LogH0 = N3.frac (3918399484069513949372619260233868373767983271642784259328894960469714176978911425933575877563060382505345837502131303229468) (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493) := by simp only [q11EdgeS005G000082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P02LogP6 = N3.frac (261210234615241531013737736554050364106170838381798330937265031272993527941877247573198840830973967643748192313649571797890869140625) (7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921) := by simp only [q11EdgeS005G000082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (639171939723 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1188927753611 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1188927753611 ≤ (89416125835 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G000082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89416125835 : Int) * (3918399484069513949372619260233868373767983271642784259328894960469714176978911425933575877563060382505345837502131303229468 : Int) * (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 : Int) = (350368101339358737184389943076616186037664805311386184501909744436857313555229804202595903019699160309801235966284034690258652568105780 : Int) * 1188927753611 * 3911000625523540616820164100581001359511941652117119227217374012491595471591442516867145140519981603310477294473520918416493 := by decide +kernel
  have hBridge21 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0) = N3.frac (350368101339358737184389943076616186037664805311386184501909744436857313555229804202595903019699160309801235966284034690258652568105780) (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (350368101339358737184389943076616186037664805311386184501909744436857313555229804202595903019699160309801235966284034690258652568105780 : Int) * (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 : Int) = (700736202678717474368779886153232372075329610622772369003819488873714627110459608405191806039398320619602471932568069380517305136211560 : Int) * 1 * 4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) = N3.frac (700736202678717474368779886153232372075329610622772369003819488873714627110459608405191806039398320619602471932568069380517305136211560) (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9484644250592251624892336776376167320600720310598487620949446326085737189263517435513416256023617634938898236464332055006441984933690077653376331994407116731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89416125835 : Int) * (261210234615241531013737736554050364106170838381798330937265031272993527941877247573198840830973967643748192313649571797890869140625 : Int) * (9484644250592251624892336776376167320600720310598487620949446326085737189263517435513416256023617634938898236464332055006441984933690077653376331994407116731 : Int) = (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875 : Int) * 1188927753611 * 7977477371342018753432500046980491161850807776296937085320118494159791717244811170857441184342276070416338878616410765349351725752200666493131921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) = N3.frac (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875) (9484644250592251624892336776376167320600720310598487620949446326085737189263517435513416256023617634938898236464332055006441984933690077653376331994407116731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1188927753611 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (89416125835 : Int) * (89416125835 : Int) * (1413549203306498723539321 : Int) = (7995243559340554447225 : Int) * 1188927753611 * 1188927753611 := by decide +kernel
  have hBridge36 : (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) = N3.frac (7995243559340554447225) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G000082P02LogY ^ 2) = (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogY) := pow_two q11EdgeS005G000082P02LogY
  have hBridge38 : (q11EdgeS005G000082P02LogY ^ 2) = N3.frac (7995243559340554447225) (1413549203306498723539321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1413549203306498723539321 - (7995243559340554447225 : Int) * 1) * (1413549203306498723539321 : Int) = (1405553959747158169092096 : Int) * 1 * 1413549203306498723539321 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2)) = N3.frac (1405553959747158169092096) (1413549203306498723539321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9484644250592251624892336776376167320600720310598487620949446326085737189263517435513416256023617634938898236464332055006441984933690077653376331994407116731 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1413549203306498723539321 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9430997698579911436260752299315868903543371164616925214980211780290003424455993523081321204400565230026685982286582673153827193966483790906979455343846752256 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1405553959747158169092096 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875 : Int) * 1413549203306498723539321 * (9430997698579911436260752299315868903543371164616925214980211780290003424455993523081321204400565230026685982286582673153827193966483790906979455343846752256 : Int) = (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875 : Int) * 9484644250592251624892336776376167320600720310598487620949446326085737189263517435513416256023617634938898236464332055006441984933690077653376331994407116731 * (1405553959747158169092096 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))) = N3.frac (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875) (9430997698579911436260752299315868903543371164616925214980211780290003424455993523081321204400565230026685982286582673153827193966483790906979455343846752256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (9430997698579911436260752299315868903543371164616925214980211780290003424455993523081321204400565230026685982286582673153827193966483790906979455343846752256 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875 : Int) * (4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128 : Int) = (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875 : Int) * 1 * 9430997698579911436260752299315868903543371164616925214980211780290003424455993523081321204400565230026685982286582673153827193966483790906979455343846752256 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2)))) = N3.frac (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875) (4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G000082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G000082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G000082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1278343879447 : Int) * 549755813888 - (639171939723 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G000082P02LogUp - q11EdgeS005G000082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1278343879446 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (639171939723 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1278343879446 : Int) = (1 : Int) * 1099511627776 * (639171939723 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G000082P02LogUp - q11EdgeS005G000082P02LogDown) / q11EdgeS005G000082P02LogDown) = N3.frac (1) (1278343879446) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((700736202678717474368779886153232372075329610622772369003819488873714627110459608405191806039398320619602471932568069380517305136211560 : Int) * 4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128 - (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875 : Int) * 4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223) * (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) = (164153757402204359561851350556132566905532272332104494701122934659787319807340498768106436233052623213460961708154926279086930873440981874116756343071626976835 : Int) * 4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 * 4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) = N3.frac (164153757402204359561851350556132566905532272332104494701122934659787319807340498768106436233052623213460961708154926279086930873440981874116756343071626976835) (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G000082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((164153757402204359561851350556132566905532272332104494701122934659787319807340498768106436233052623213460961708154926279086930873440981874116756343071626976835 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568) * (519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 : Int) = (438301697048136325389426390027536061375057820141112159612491201117732939119357641629739565810121911537441745220050794172140242695999092127181136205564146576324603337925148703 : Int) * 1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) + ((q11EdgeS005G000082P02LogK : Rat) * L2.lo)) = N3.frac (438301697048136325389426390027536061375057820141112159612491201117732939119357641629739565810121911537441745220050794172140242695999092127181136205564146576324603337925148703) (519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((700736202678717474368779886153232372075329610622772369003819488873714627110459608405191806039398320619602471932568069380517305136211560 : Int) * 4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128 + (23356407207746309546042428565405046635844938984754327332679463527051199531591484535128595925218504256442606814971069899974077142675643310546875 : Int) * 4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223) * (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) = (164153757402215150221981329351142838507529489463650255062933891159015017719489996422290031498907852624778412657121402763435447507734769897756672490281099633085 : Int) * 4649897188074918976355115026072156206309469795780510605092208775062042057056553918749890849249116660082971890698624170454738621782706223 * 4715498849289955718130376149657934451771685582308462607490105890145001712227996761540660602200282615013342991143291336576913596983241895453489727671923376128 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) = N3.frac (164153757402215150221981329351142838507529489463650255062933891159015017719489996422290031498907852624778412657121402763435447507734769897756672490281099633085) (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1278343879446 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((164153757402215150221981329351142838507529489463650255062933891159015017719489996422290031498907852624778412657121402763435447507734769897756672490281099633085 : Int) * 1278343879446 + (1 : Int) * 1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568) * (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) = (164153757403067252893023212581064759203819541655321832732394247077651911916963945905214168676656819980558449871497727581229063610318161122451492178650622108093 : Int) * 1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 * 1278343879446 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) + ((q11EdgeS005G000082P02LogUp - q11EdgeS005G000082P02LogDown) / q11EdgeS005G000082P02LogDown)) = N3.frac (164153757403067252893023212581064759203819541655321832732394247077651911916963945905214168676656819980558449871497727581229063610318161122451492178650622108093) (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G000082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((164153757403067252893023212581064759203819541655321832732394247077651911916963945905214168676656819980558449871497727581229063610318161122451492178650622108093 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568) * (519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 : Int) = (438301697048547784993814218024323214652061769408398613283770427319447381835934056499873551252821755906859594170651926844550356492152770805256927982451145710916543324674899937 : Int) * 1089280234185979770888116890570982858359259369513254862330214460623495395524667251915892599108265284068082230954100298749267040903128877849756127092214299885568 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) + ((q11EdgeS005G000082P02LogUp - q11EdgeS005G000082P02LogDown) / q11EdgeS005G000082P02LogDown)) + ((q11EdgeS005G000082P02LogK : Rat) * L2.hi)) = N3.frac (438301697048547784993814218024323214652061769408398613283770427319447381835934056499873551252821755906859594170651926844550356492152770805256927982451145710916543324674899937) (519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (927819005933 : Int) * 519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 ≤ (438301697048136325389426390027536061375057820141112159612491201117732939119357641629739565810121911537441745220050794172140242695999092127181136205564146576324603337925148703 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (438301697048136325389426390027536061375057820141112159612491201117732939119357641629739565810121911537441745220050794172140242695999092127181136205564146576324603337925148703 : Int) * 1099511627776 < ((927819005933 : Int)+1) * 519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) + ((q11EdgeS005G000082P02LogK : Rat) * L2.lo))) = N3.frac (927819005933) 1099511627776 := root129_rdn_cert (927819005933 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((927819005934 : Int)-1) * 519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 < (438301697048547784993814218024323214652061769408398613283770427319447381835934056499873551252821755906859594170651926844550356492152770805256927982451145710916543324674899937 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (438301697048547784993814218024323214652061769408398613283770427319447381835934056499873551252821755906859594170651926844550356492152770805256927982451145710916543324674899937 : Int) * 1099511627776 ≤ (927819005934 : Int) * 519409291356077084964807935033313206843976673847796851315600614845035264742215753515192317537434236558953395344782018065103073550762595105054915948969984000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) + ((q11EdgeS005G000082P02LogUp - q11EdgeS005G000082P02LogDown) / q11EdgeS005G000082P02LogDown)) + ((q11EdgeS005G000082P02LogK : Rat) * L2.hi))) = N3.frac (927819005934) 1099511627776 := root129_rup_cert (927819005934 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G000082P02LogPositive.lo = N3.frac (927819005933) (1099511627776) := by simp only [q11EdgeS005G000082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G000082P02LogPositive.hi = N3.frac (463909502967) (549755813888) := by simp only [q11EdgeS005G000082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (927819005933 : Int) * 1099511627776 = (927819005933 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) + ((q11EdgeS005G000082P02LogK : Rat) * L2.lo))) = q11EdgeS005G000082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (927819005934 : Int) * 549755813888 = (463909502967 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P02LogY * q11EdgeS005G000082P02LogP6) / ((1 : Rat) - (q11EdgeS005G000082P02LogY ^ 2))))) + ((q11EdgeS005G000082P02LogUp - q11EdgeS005G000082P02LogDown) / q11EdgeS005G000082P02LogDown)) + ((q11EdgeS005G000082P02LogK : Rat) * L2.hi))) = q11EdgeS005G000082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G000082P02LogValue : QI := ⟨((927819005933 : Rat) / 1099511627776), ((463909502967 : Rat) / 549755813888)⟩
theorem q11EdgeS005G000082P02LogValue_exact : logI q11EdgeS005G000082P02LogArgument = q11EdgeS005G000082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P02LogArgument q11EdgeS005G000082P02LogK q11EdgeS005G000082P02LogPositive q11EdgeS005G000082P02LogValue q11EdgeS005G000082P02LogK_exact q11EdgeS005G000082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P02LogArgument = N3.frac (491164673726988228707460905203504597958521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (491164673726988228707460905203504597958521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P02LogPositive.lo = N3.frac (927819005933) (1099511627776) := by simp only [q11EdgeS005G000082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P02LogPositive.hi = N3.frac (463909502967) (549755813888) := by simp only [q11EdgeS005G000082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P02LogValue.lo = N3.frac (927819005933) (1099511627776) := by simp only [q11EdgeS005G000082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P02LogValue.hi = N3.frac (463909502967) (549755813888) := by simp only [q11EdgeS005G000082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (927819005933 : Int) * 1099511627776 = (927819005933 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P02LogPositive.lo = q11EdgeS005G000082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (463909502967 : Int) * 549755813888 = (463909502967 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P02LogPositive.hi = q11EdgeS005G000082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P02AtanMagnitude : Rat := ((500109289546341593461 : Rat) / 490973901787500000000)
def q11EdgeS005G000082P02AtanReduced : Rat := ((490973901787500000000 : Rat) / 500109289546341593461)
def q11EdgeS005G000082P02AtanRatio : Rat := ((463567738510975219617 : Rat) / 3473358863547866373844)
def q11EdgeS005G000082P02AtanDown : Rat := ((73372510411 : Rat) / 549755813888)
def q11EdgeS005G000082P02AtanUp : Rat := ((146745020823 : Rat) / 1099511627776)
def q11EdgeS005G000082P02AtanIndex : Nat := 3
theorem q11EdgeS005G000082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P02AtanArgument = q11EdgeS005G000082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P02AtanArgument = N3.frac (500109289546341593461) (490973901787500000000) := by simp only [q11EdgeS005G000082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 490973901787500000000 ≤ (500109289546341593461 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P02AtanMagnitude = N3.frac (500109289546341593461) (490973901787500000000) := by simp only [q11EdgeS005G000082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (500109289546341593461 : Int) * 490973901787500000000 = (500109289546341593461 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P02AtanArgument = q11EdgeS005G000082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P02AtanMagnitude = q11EdgeS005G000082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P02AtanMagnitude = N3.frac (500109289546341593461) (490973901787500000000) := by simp only [q11EdgeS005G000082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 490973901787500000000 < (500109289546341593461 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 490973901787500000000 * (500109289546341593461 : Int) = (490973901787500000000 : Int) * 1 * (500109289546341593461 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082P02AtanMagnitude) = N3.frac (490973901787500000000) (500109289546341593461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082P02AtanReduced = N3.frac (490973901787500000000) (500109289546341593461) := by simp only [q11EdgeS005G000082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (490973901787500000000 : Int) * 500109289546341593461 = (490973901787500000000 : Int) * 500109289546341593461 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082P02AtanMagnitude) = q11EdgeS005G000082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082P02AtanIndex_exact : atIdx q11EdgeS005G000082P02AtanReduced = q11EdgeS005G000082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P02AtanReduced = N3.frac (490973901787500000000) (500109289546341593461) := by simp only [q11EdgeS005G000082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (500109289546341593461 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 500109289546341593461 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (500109289546341593461 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 500109289546341593461 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (500109289546341593461 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 500109289546341593461 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G000082P02AtanIndex]
theorem q11EdgeS005G000082P02AtanRatio_exact : (q11EdgeS005G000082P02AtanReduced - (q11EdgeS005G000082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P02AtanReduced * ((q11EdgeS005G000082P02AtanIndex : Rat) / 4)) = q11EdgeS005G000082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P02AtanReduced = N3.frac (490973901787500000000) (500109289546341593461) := by simp only [q11EdgeS005G000082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G000082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2000437158185366373844 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((490973901787500000000 : Int) * 4 - (3 : Int) * 500109289546341593461) * (2000437158185366373844 : Int) = (463567738510975219617 : Int) * 500109289546341593461 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P02AtanReduced - ((q11EdgeS005G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (463567738510975219617) (2000437158185366373844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (490973901787500000000 : Int) * (3 : Int) * (500109289546341593461 : Int) = (368230426340625000000 : Int) * 500109289546341593461 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P02AtanReduced * ((q11EdgeS005G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (368230426340625000000) (500109289546341593461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 500109289546341593461 + (368230426340625000000 : Int) * 1) * (500109289546341593461 : Int) = (868339715886966593461 : Int) * 1 * 500109289546341593461 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P02AtanReduced * ((q11EdgeS005G000082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (868339715886966593461) (500109289546341593461) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2000437158185366373844 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (500109289546341593461 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3473358863547866373844 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (868339715886966593461 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (463567738510975219617 : Int) * 500109289546341593461 * (3473358863547866373844 : Int) = (463567738510975219617 : Int) * 2000437158185366373844 * (868339715886966593461 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P02AtanReduced - ((q11EdgeS005G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P02AtanReduced * ((q11EdgeS005G000082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (463567738510975219617) (3473358863547866373844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P02AtanRatio = N3.frac (463567738510975219617) (3473358863547866373844) := by simp only [q11EdgeS005G000082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3473358863547866373844 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3473358863547866373844 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (463567738510975219617 : Int) * 3473358863547866373844 = (463567738510975219617 : Int) * 3473358863547866373844 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P02AtanReduced - ((q11EdgeS005G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P02AtanReduced * ((q11EdgeS005G000082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P02AtanDown_exact : rdn q11EdgeS005G000082P02AtanRatio = q11EdgeS005G000082P02AtanDown := by
  have hBridge1 : q11EdgeS005G000082P02AtanRatio = N3.frac (463567738510975219617) (3473358863547866373844) := by simp only [q11EdgeS005G000082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3473358863547866373844 : Nat) := by decide +kernel
  have hInt3 : (146745020822 : Int) * 3473358863547866373844 ≤ (463567738510975219617 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (463567738510975219617 : Int) * 1099511627776 < ((146745020822 : Int)+1) * 3473358863547866373844 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P02AtanRatio) = N3.frac (146745020822) 1099511627776 := root129_rdn_cert (146745020822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (146745020822 : Int) * 549755813888 = (73372510411 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P02AtanRatio) = q11EdgeS005G000082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P02AtanUp_exact : rup q11EdgeS005G000082P02AtanRatio = q11EdgeS005G000082P02AtanUp := by
  have hBridge1 : q11EdgeS005G000082P02AtanRatio = N3.frac (463567738510975219617) (3473358863547866373844) := by simp only [q11EdgeS005G000082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3473358863547866373844 : Nat) := by decide +kernel
  have hInt3 : ((146745020823 : Int)-1) * 3473358863547866373844 < (463567738510975219617 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (463567738510975219617 : Int) * 1099511627776 ≤ (146745020823 : Int) * 3473358863547866373844 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P02AtanRatio) = N3.frac (146745020823) 1099511627776 := root129_rup_cert (146745020823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P02AtanUp = N3.frac (146745020823) (1099511627776) := by simp only [q11EdgeS005G000082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (146745020823 : Int) * 1099511627776 = (146745020823 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P02AtanRatio) = q11EdgeS005G000082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P02AtanH0 : Rat := ((8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G000082P02AtanH1 : Rat := ((9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G000082P02AtanH2 : Rat := ((18891546874959694415183446506396482017888935547362962211588341856251983117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G000082P02AtanH3 : Rat := ((8919582826396908516983035530309215065148219881999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G000082P02AtanH4 : Rat := ((3276094276384119499941695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G000082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P02AtanP1 : Rat := ((5383525284012303388921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G000082P02AtanP2 : Rat := ((28982344483599751866670329330506941385544241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G000082P02AtanP3 : Rat := ((156027184317413768566370041496705652285627793974045945404274753961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G000082P02AtanP4 : Rat := ((839976291766044967697683244005196417007126497252748258189506687078154574797923768266081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G000082P02AtanP5 : Rat := ((4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G000082P02AtanP6 : Rat := ((24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G000082P02AtanH6_exact : hsum (-q11EdgeS005G000082P02AtanDown ^ 2) 6 0 = q11EdgeS005G000082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge8 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (-5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P02AtanH5_exact : hsum (-q11EdgeS005G000082P02AtanDown ^ 2) 5 1 = q11EdgeS005G000082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge8 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (-5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5383525284012303388921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH6)) = q11EdgeS005G000082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P02AtanDown ^ 2) 5 0 q11EdgeS005G000082P02AtanH6 q11EdgeS005G000082P02AtanH5 q11EdgeS005G000082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_889630912d3b3e41 : q11EdgeS005G000082P02AtanH4 = N3.frac (3276094276384119499941695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanH4_exact : hsum (-q11EdgeS005G000082P02AtanDown ^ 2) 4 2 = q11EdgeS005G000082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge8 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (-5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P02AtanH4 = N3.frac (3276094276384119499941695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_889630912d3b3e41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5383525284012303388921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-5383525284012303388921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH5) = N3.frac (-5383525284012303388921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-5383525284012303388921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3276094276384119499941695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH5)) = N3.frac (3276094276384119499941695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3276094276384119499941695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3276094276384119499941695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH5)) = q11EdgeS005G000082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P02AtanDown ^ 2) 4 1 q11EdgeS005G000082P02AtanH5 q11EdgeS005G000082P02AtanH4 q11EdgeS005G000082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7b7d281531bf8c97 : q11EdgeS005G000082P02AtanH3 = N3.frac (8919582826396908516983035530309215065148219881999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanH3_exact : hsum (-q11EdgeS005G000082P02AtanDown ^ 2) 3 3 = q11EdgeS005G000082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge8 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (-5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P02AtanH3 = N3.frac (8919582826396908516983035530309215065148219881999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b7d281531bf8c97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P02AtanH4 = N3.frac (3276094276384119499941695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_889630912d3b3e41
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5383525284012303388921 : Int) * (3276094276384119499941695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-17636936369721898486037767446112302710408961095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH4) = N3.frac (-17636936369721898486037767446112302710408961095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-17636936369721898486037767446112302710408961095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8919582826396908516983035530309215065148219881999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH4)) = N3.frac (8919582826396908516983035530309215065148219881999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8919582826396908516983035530309215065148219881999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8919582826396908516983035530309215065148219881999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH4)) = q11EdgeS005G000082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P02AtanDown ^ 2) 3 2 q11EdgeS005G000082P02AtanH4 q11EdgeS005G000082P02AtanH3 q11EdgeS005G000082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_955378847196ee45 : q11EdgeS005G000082P02AtanH2 = N3.frac (18891546874959694415183446506396482017888935547362962211588341856251983117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanH2_exact : hsum (-q11EdgeS005G000082P02AtanDown ^ 2) 2 4 = q11EdgeS005G000082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge8 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (-5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P02AtanH2 = N3.frac (18891546874959694415183446506396482017888935547362962211588341856251983117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_955378847196ee45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P02AtanH3 = N3.frac (8919582826396908516983035530309215065148219881999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b7d281531bf8c97
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5383525284012303388921 : Int) * (8919582826396908516983035530309215065148219881999 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-48018799668749680717139348767086507261107704698669863864435058423933079 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH3) = N3.frac (-48018799668749680717139348767086507261107704698669863864435058423933079) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-48018799668749680717139348767086507261107704698669863864435058423933079 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18891546874959694415183446506396482017888935547362962211588341856251983117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH3)) = N3.frac (18891546874959694415183446506396482017888935547362962211588341856251983117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18891546874959694415183446506396482017888935547362962211588341856251983117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18891546874959694415183446506396482017888935547362962211588341856251983117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH3)) = q11EdgeS005G000082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P02AtanDown ^ 2) 2 3 q11EdgeS005G000082P02AtanH3 q11EdgeS005G000082P02AtanH2 q11EdgeS005G000082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c563570dd4e5d96f : q11EdgeS005G000082P02AtanH1 = N3.frac (9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanH1_exact : hsum (-q11EdgeS005G000082P02AtanDown ^ 2) 1 5 = q11EdgeS005G000082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge8 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (-5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P02AtanH1 = N3.frac (9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c563570dd4e5d96f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P02AtanH2 = N3.frac (18891546874959694415183446506396482017888935547362962211588341856251983117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_955378847196ee45
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5383525284012303388921 : Int) * (18891546874959694415183446506396482017888935547362962211588341856251983117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-101703120255449131413575609042036242261885819455567157044644304722807842248517601451665976846757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH2) = N3.frac (-101703120255449131413575609042036242261885819455567157044644304722807842248517601451665976846757) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-101703120255449131413575609042036242261885819455567157044644304722807842248517601451665976846757 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH2)) = N3.frac (9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH2)) = q11EdgeS005G000082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P02AtanDown ^ 2) 1 4 q11EdgeS005G000082P02AtanH2 q11EdgeS005G000082P02AtanH1 q11EdgeS005G000082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_84cbd41caed89165 : q11EdgeS005G000082P02AtanH0 = N3.frac (8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanH0_exact : hsum (-q11EdgeS005G000082P02AtanDown ^ 2) 0 6 = q11EdgeS005G000082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge8 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (-5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P02AtanH0 = N3.frac (8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_84cbd41caed89165
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P02AtanH1 = N3.frac (9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c563570dd4e5d96f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5383525284012303388921 : Int) * (9535269639465844404392088729340122712293284974770737332364859824318847561175856755097245001324123 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-51333365193939253736295682058376890725506169518514776204970224431546332834424204126883873249104376104052845845248241283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH1) = N3.frac (-51333365193939253736295682058376890725506169518514776204970224431546332834424204126883873249104376104052845845248241283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-51333365193939253736295682058376890725506169518514776204970224431546332834424204126883873249104376104052845845248241283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH1)) = N3.frac (8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P02AtanDown ^ 2)) * q11EdgeS005G000082P02AtanH1)) = q11EdgeS005G000082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P02AtanDown ^ 2) 0 5 q11EdgeS005G000082P02AtanH1 q11EdgeS005G000082P02AtanH0 q11EdgeS005G000082P02AtanH1_exact hBridge33
theorem q11EdgeS005G000082P02AtanP0_exact : (q11EdgeS005G000082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3bfc2a070dc50b70 : q11EdgeS005G000082P02AtanP1 = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanP1_exact : (q11EdgeS005G000082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P02AtanP1 = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3bfc2a070dc50b70
  have hBridge2 : q11EdgeS005G000082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge10 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5383525284012303388921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P02AtanP0 * (q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5383525284012303388921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5383525284012303388921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P02AtanP0 * (q11EdgeS005G000082P02AtanDown ^ 2)) = q11EdgeS005G000082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02AtanDown ^ 2) 0 q11EdgeS005G000082P02AtanP0 q11EdgeS005G000082P02AtanP1 q11EdgeS005G000082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c9d035afa4203f4 : q11EdgeS005G000082P02AtanP2 = N3.frac (28982344483599751866670329330506941385544241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanP2_exact : (q11EdgeS005G000082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P02AtanP2 = N3.frac (28982344483599751866670329330506941385544241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c9d035afa4203f4
  have hBridge2 : q11EdgeS005G000082P02AtanP1 = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3bfc2a070dc50b70
  have hBridge3 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge10 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5383525284012303388921 : Int) * (5383525284012303388921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (28982344483599751866670329330506941385544241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P02AtanP1 * (q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (28982344483599751866670329330506941385544241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28982344483599751866670329330506941385544241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (28982344483599751866670329330506941385544241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P02AtanP1 * (q11EdgeS005G000082P02AtanDown ^ 2)) = q11EdgeS005G000082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02AtanDown ^ 2) 1 q11EdgeS005G000082P02AtanP1 q11EdgeS005G000082P02AtanP2 q11EdgeS005G000082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb0163d9e843f185 : q11EdgeS005G000082P02AtanP3 = N3.frac (156027184317413768566370041496705652285627793974045945404274753961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanP3_exact : (q11EdgeS005G000082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P02AtanP3 = N3.frac (156027184317413768566370041496705652285627793974045945404274753961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb0163d9e843f185
  have hBridge2 : q11EdgeS005G000082P02AtanP2 = N3.frac (28982344483599751866670329330506941385544241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c9d035afa4203f4
  have hBridge3 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge10 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28982344483599751866670329330506941385544241 : Int) * (5383525284012303388921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (156027184317413768566370041496705652285627793974045945404274753961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P02AtanP2 * (q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (156027184317413768566370041496705652285627793974045945404274753961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156027184317413768566370041496705652285627793974045945404274753961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (156027184317413768566370041496705652285627793974045945404274753961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P02AtanP2 * (q11EdgeS005G000082P02AtanDown ^ 2)) = q11EdgeS005G000082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02AtanDown ^ 2) 2 q11EdgeS005G000082P02AtanP2 q11EdgeS005G000082P02AtanP3 q11EdgeS005G000082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f09e7efa2f4e9a3c : q11EdgeS005G000082P02AtanP4 = N3.frac (839976291766044967697683244005196417007126497252748258189506687078154574797923768266081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanP4_exact : (q11EdgeS005G000082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P02AtanP4 = N3.frac (839976291766044967697683244005196417007126497252748258189506687078154574797923768266081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f09e7efa2f4e9a3c
  have hBridge2 : q11EdgeS005G000082P02AtanP3 = N3.frac (156027184317413768566370041496705652285627793974045945404274753961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb0163d9e843f185
  have hBridge3 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge10 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156027184317413768566370041496705652285627793974045945404274753961 : Int) * (5383525284012303388921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (839976291766044967697683244005196417007126497252748258189506687078154574797923768266081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P02AtanP3 * (q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (839976291766044967697683244005196417007126497252748258189506687078154574797923768266081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (839976291766044967697683244005196417007126497252748258189506687078154574797923768266081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (839976291766044967697683244005196417007126497252748258189506687078154574797923768266081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P02AtanP3 * (q11EdgeS005G000082P02AtanDown ^ 2)) = q11EdgeS005G000082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02AtanDown ^ 2) 3 q11EdgeS005G000082P02AtanP3 q11EdgeS005G000082P02AtanP4 q11EdgeS005G000082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca91c6cb954c51f8 : q11EdgeS005G000082P02AtanP5 = N3.frac (4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanP5_exact : (q11EdgeS005G000082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P02AtanP5 = N3.frac (4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca91c6cb954c51f8
  have hBridge2 : q11EdgeS005G000082P02AtanP4 = N3.frac (839976291766044967697683244005196417007126497252748258189506687078154574797923768266081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f09e7efa2f4e9a3c
  have hBridge3 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge10 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (839976291766044967697683244005196417007126497252748258189506687078154574797923768266081 : Int) * (5383525284012303388921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P02AtanP4 * (q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P02AtanP4 * (q11EdgeS005G000082P02AtanDown ^ 2)) = q11EdgeS005G000082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02AtanDown ^ 2) 4 q11EdgeS005G000082P02AtanP4 q11EdgeS005G000082P02AtanP5 q11EdgeS005G000082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7aca70591a2d4abd : q11EdgeS005G000082P02AtanP6 = N3.frac (24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanP6_exact : (q11EdgeS005G000082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P02AtanP6 = N3.frac (24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7aca70591a2d4abd
  have hBridge2 : q11EdgeS005G000082P02AtanP5 = N3.frac (4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca91c6cb954c51f8
  have hBridge3 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73372510411 : Int) * (73372510411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5383525284012303388921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P02AtanDown ^ 2) = (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanDown) := pow_two q11EdgeS005G000082P02AtanDown
  have hBridge10 : (q11EdgeS005G000082P02AtanDown ^ 2) = N3.frac (5383525284012303388921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4522033604693398651283458033504675817245733979409961162574514313228932061577144578021698144196291472355488601 : Int) * (5383525284012303388921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P02AtanP5 * (q11EdgeS005G000082P02AtanDown ^ 2)) = N3.frac (24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P02AtanP5 * (q11EdgeS005G000082P02AtanDown ^ 2)) = q11EdgeS005G000082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P02AtanDown ^ 2) 5 q11EdgeS005G000082P02AtanP5 q11EdgeS005G000082P02AtanP6 q11EdgeS005G000082P02AtanP5_exact hBridge19
def q11EdgeS005G000082P02AtanSeries : QI := ⟨((2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269 : Rat) / (45045 * 2 ^ 507)), ((2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G000082P02AtanShifted : QI := ⟨((1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G000082P02AtanPositive : QI := ⟨((1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G000082P02AtanValue : QI := ⟨((873688961525 : Rat) / 1099511627776), ((109211120191 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_67e91cdf421b47b9 : q11EdgeS005G000082P02AtanSeries.lo = N3.frac (2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d067ff3b9fd27e1 : q11EdgeS005G000082P02AtanSeries.hi = N3.frac (2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanSeries_exact : atser q11EdgeS005G000082P02AtanRatio = q11EdgeS005G000082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P02AtanRatio q11EdgeS005G000082P02AtanDown q11EdgeS005G000082P02AtanUp q11EdgeS005G000082P02AtanH0 q11EdgeS005G000082P02AtanP6 q11EdgeS005G000082P02AtanSeries
    q11EdgeS005G000082P02AtanDown_exact q11EdgeS005G000082P02AtanUp_exact q11EdgeS005G000082P02AtanH0_exact q11EdgeS005G000082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P02AtanDown = N3.frac (73372510411) (549755813888) := by simp only [q11EdgeS005G000082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P02AtanUp = N3.frac (146745020823) (1099511627776) := by simp only [q11EdgeS005G000082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P02AtanH0 = N3.frac (8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_84cbd41caed89165
  have hBridge7 : q11EdgeS005G000082P02AtanP6 = N3.frac (24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7aca70591a2d4abd
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (73372510411 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (73372510411 : Int) * (8686455528918500456378704250549470906688976811099902676879243320893984927212797221060343811434174516401224977285191274877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (637347048730261186306154728982131006571578560611365189520409049552096122899198041314681944763693390545839769899010935332039045244447 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanH0) = N3.frac (637347048730261186306154728982131006571578560611365189520409049552096122899198041314681944763693390545839769899010935332039045244447) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73372510411 : Int) * (24344482246020209045228369828893378634365761994543059104354718097572510993057139518766392590284660381504270832607552980227085189521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1786215777046522451487414935143037712458966834326558729322054889051109176665496918058566670207574501295521343506461319318945885212313480603131 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanP6) = N3.frac (1786215777046522451487414935143037712458966834326558729322054889051109176665496918058566670207574501295521343506461319318945885212313480603131) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1786215777046522451487414935143037712458966834326558729322054889051109176665496918058566670207574501295521343506461319318945885212313480603131 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1786215777046522451487414935143037712458966834326558729322054889051109176665496918058566670207574501295521343506461319318945885212313480603131 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanP6) / (13 : Rat)) = N3.frac (1786215777046522451487414935143037712458966834326558729322054889051109176665496918058566670207574501295521343506461319318945885212313480603131) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((637347048730261186306154728982131006571578560611365189520409049552096122899198041314681944763693390545839769899010935332039045244447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1786215777046522451487414935143037712458966834326558729322054889051109176665496918058566670207574501295521343506461319318945885212313480603131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanH0) - ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanP6) / (13 : Rat))) = N3.frac (2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((637347048730261186306154728982131006571578560611365189520409049552096122899198041314681944763693390545839769899010935332039045244447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1786215777046522451487414935143037712458966834326558729322054889051109176665496918058566670207574501295521343506461319318945885212313480603131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2504142235618076254897591650829799600073103135054292234954787385155749089569190890179248223424851482681789723716930608567838067367817058938801466872081814099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanH0) + ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanP6) / (13 : Rat))) = N3.frac (2504142235618076254897591650829799600073103135054292234954787385155749089569190890179248223424851482681789723716930608567838067367817058938801466872081814099) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((146745020823 : Int) * 549755813888 - (73372510411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082P02AtanUp - q11EdgeS005G000082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2504142235618076254897591650829799600073103135054292234954787385155749089569190890179248223424851482681789723716930608567838067367817058938801466872081814099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanH0) + ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P02AtanUp - q11EdgeS005G000082P02AtanDown)) = N3.frac (2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082P02AtanSeries.lo = N3.frac (2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67e91cdf421b47b9
  have hBridge52 : q11EdgeS005G000082P02AtanSeries.hi = N3.frac (2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d067ff3b9fd27e1
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanH0) - ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanP6) / (13 : Rat))) = q11EdgeS005G000082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanH0) + ((q11EdgeS005G000082P02AtanDown * q11EdgeS005G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P02AtanUp - q11EdgeS005G000082P02AtanDown)) = q11EdgeS005G000082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_288c04b04f7b5b86 : q11EdgeS005G000082P02AtanShifted.lo = N3.frac (1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd3b13261c3e6c81 : q11EdgeS005G000082P02AtanShifted.hi = N3.frac (1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanShifted_exact : atanS q11EdgeS005G000082P02AtanReduced = q11EdgeS005G000082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P02AtanReduced q11EdgeS005G000082P02AtanRatio q11EdgeS005G000082P02AtanIndex q11EdgeS005G000082P02AtanSeries q11EdgeS005G000082P02AtanShifted
    q11EdgeS005G000082P02AtanIndex_exact q11EdgeS005G000082P02AtanRatio_exact q11EdgeS005G000082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P02AtanSeries.lo = N3.frac (2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67e91cdf421b47b9
  have hBridge9 : q11EdgeS005G000082P02AtanSeries.hi = N3.frac (2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d067ff3b9fd27e1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2504142235605697779562659250240991814572561883706951594792904333161547249188066703584956329782705615657251232422952645657338290424936763954280134451502116269 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G000082P02AtanSeries.lo) = N3.frac (1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2504142235635241680123297689655798629274279059888575145518305894126751375365861406533634983966638492986049366763914788757335596826841162218156147146937995859 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G000082P02AtanSeries.hi) = N3.frac (1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P02AtanShifted.lo = N3.frac (1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_288c04b04f7b5b86
  have hBridge21 : q11EdgeS005G000082P02AtanShifted.hi = N3.frac (1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd3b13261c3e6c81
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G000082P02AtanSeries.lo) = q11EdgeS005G000082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G000082P02AtanSeries.hi) = q11EdgeS005G000082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d39dc24282a9ed59 : q11EdgeS005G000082P02AtanPositive.lo = N3.frac (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5b83909a6f9ff19 : q11EdgeS005G000082P02AtanPositive.hi = N3.frac (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P02AtanPositive_exact : atanP q11EdgeS005G000082P02AtanMagnitude = q11EdgeS005G000082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P02AtanMagnitude q11EdgeS005G000082P02AtanReduced q11EdgeS005G000082P02AtanShifted q11EdgeS005G000082P02AtanPositive
    q11EdgeS005G000082P02AtanReduced_exact q11EdgeS005G000082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P02AtanMagnitude = N3.frac (500109289546341593461) (490973901787500000000) := by simp only [q11EdgeS005G000082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 490973901787500000000 < (500109289546341593461 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G000082P02AtanShifted.lo = N3.frac (1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_288c04b04f7b5b86
  have hBridge24 : q11EdgeS005G000082P02AtanShifted.hi = N3.frac (1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd3b13261c3e6c81
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1397067534717012443273678820121955308362237303434412480147289604734498474435051379174280362627036694751827235436713319768874722030678168203818111045796705517944558624760803 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082P02AtanShifted.hi) = N3.frac (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1397067534714194917354764785846310045295929813580743862058253980515691503131263586492854064620798606745773129896581641354231281516134661675068824662688768300818555407899677 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082P02AtanShifted.lo) = N3.frac (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082P02AtanPositive.lo = N3.frac (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d39dc24282a9ed59
  have hBridge46 : q11EdgeS005G000082P02AtanPositive.hi = N3.frac (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5b83909a6f9ff19
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082P02AtanShifted.hi) = q11EdgeS005G000082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082P02AtanShifted.lo) = q11EdgeS005G000082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082P02AtanValue_exact : atanI q11EdgeS005G000082P02AtanArgument = q11EdgeS005G000082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P02AtanArgument q11EdgeS005G000082P02AtanMagnitude q11EdgeS005G000082P02AtanPositive q11EdgeS005G000082P02AtanValue
    q11EdgeS005G000082P02AtanMagnitude_exact q11EdgeS005G000082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P02AtanArgument = N3.frac (500109289546341593461) (490973901787500000000) := by simp only [q11EdgeS005G000082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 490973901787500000000 ≤ (500109289546341593461 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P02AtanPositive.lo = N3.frac (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d39dc24282a9ed59
  have hBridge10 : q11EdgeS005G000082P02AtanPositive.hi = N3.frac (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5b83909a6f9ff19
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (873688961525 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1366071849838698860607895331003876159258868661693659616988574286047983140683032284123386332339892352063286944732676769638314578671149664908825765013709097478395831204708352 rfl
  have hInt13 : (1430248502692716185873412076834270089212156350610012148501121323814404986769135834278918605598047210458948744299352731794873961497121159848806861119561564030820690365979677 : Int) * 1099511627776 < ((873688961525 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 433853442308294676193180473361348496644435061011538789289194997104975194998712898063099279340043594700161427905579375364251233354111657479933799503666902521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P02AtanPositive.lo) = N3.frac (873688961525) 1099511627776 := root129_rdn_cert (873688961525 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((873688961528 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 864123784846145738850190056616419126027930975748155306344303280023858803561000008239635994498054552129318680250210829512076987625667351003017794543977146286329696782123007 rfl
  have hInt17 : (1430248502695533711801325737570650319962469219485506889869673466646737950104312473376109695282694024375935277897884089943334643874855947102568976562795807859890491405427683 : Int) * 1099511627776 ≤ (873688961528 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 935801507300847797950885747748805529875372746957043099933466003129099532120745173946849617181881394634129692388045315490488824399593971385741769973398853713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS005G000082P02AtanPositive.hi) = N3.frac (873688961528) 1099511627776 := root129_rup_cert (873688961528 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P02AtanValue.lo = N3.frac (873688961525) (1099511627776) := by simp only [q11EdgeS005G000082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P02AtanValue.hi = N3.frac (109211120191) (137438953472) := by simp only [q11EdgeS005G000082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (873688961525 : Int) * 1099511627776 = (873688961525 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P02AtanPositive.lo) = q11EdgeS005G000082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (873688961528 : Int) * 137438953472 = (109211120191 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P02AtanPositive.hi) = q11EdgeS005G000082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P02 : EV := ⟨⟨((120854362839 : Rat) / 549755813888), ((241708725683 : Rat) / 1099511627776)⟩, ⟨((927819005933 : Rat) / 2199023255552), ((463909502967 : Rat) / 1099511627776)⟩, ⟨((873688961525 : Rat) / 1099511627776), ((109211120191 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G000082P02AtU_exact : edge q11EdgeS005G000082P02U q11EdgeS005G000082Y = q11EdgeS005G000082P02 := by
  refine q11Edge082_exact q11EdgeS005G000082P02U q11EdgeS005G000082Y q11EdgeS005G000082P02LogArgument q11EdgeS005G000082P02AtanArgument q11EdgeS005G000082P02LogValue q11EdgeS005G000082P02AtanValue q11EdgeS005G000082P02
    q11EdgeS005G000082P02LogArgument_exact q11EdgeS005G000082P02AtanArgument_exact q11EdgeS005G000082P02LogValue_exact q11EdgeS005G000082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P02U = N3.frac (500109289546341593461) (459594294761086445000) := by simp only [q11EdgeS005G000082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (500109289546341593461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P02LogValue.lo = N3.frac (927819005933) (1099511627776) := by simp only [q11EdgeS005G000082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P02LogValue.hi = N3.frac (463909502967) (549755813888) := by simp only [q11EdgeS005G000082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (927819005933 : Int) * (2199023255552 : Int) = (927819005933 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.lo) = N3.frac (927819005933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (463909502967 : Int) * (1099511627776 : Int) = (463909502967 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.hi) = N3.frac (463909502967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P02AtanValue.lo = N3.frac (873688961525) (1099511627776) := by simp only [q11EdgeS005G000082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P02AtanValue.hi = N3.frac (109211120191) (137438953472) := by simp only [q11EdgeS005G000082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((927819005933 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271204249619 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1271204249619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (500109289546341593461 : Int) * (-1271204249619 : Int) * (1010658542298649812328398192640000 : Int) = (-635741054145248366242239262141359 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.lo) - (1 : Rat))) = N3.frac (-635741054145248366242239262141359) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (873688961525 : Int) * (3158307944683280663526244352 : Int) = (2680990489928738851412109375 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P02AtanValue.lo) = N3.frac (2680990489928738851412109375) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-635741054145248366242239262141359 : Int) * 3158307944683280663526244352 + (2680990489928738851412109375 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (222175902631948066209635737858641 : Int) * 1010658542298649812328398192640000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P02AtanValue.lo)) = N3.frac (222175902631948066209635737858641) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((463909502967 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-635602124809 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.hi) - (1 : Rat)) = N3.frac (-635602124809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (500109289546341593461 : Int) * (-635602124809 : Int) * (505329271149324906164199096320000 : Int) = (-317870527072374128476346460273949 : Int) * 459594294761086445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.hi) - (1 : Rat))) = N3.frac (-317870527072374128476346460273949) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (109211120191 : Int) * (394788493085410082940780544 : Int) = (335123811242243076508828125 : Int) * 91918858952217289 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P02AtanValue.hi) = N3.frac (335123811242243076508828125) (394788493085410082940780544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-317870527072374128476346460273949 : Int) * 394788493085410082940780544 + (335123811242243076508828125 : Int) * 505329271149324906164199096320000) * (505329271149324906164199096320000 : Int) = (111087951317697009454953539726051 : Int) * 505329271149324906164199096320000 * 394788493085410082940780544 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P02AtanValue.hi)) = N3.frac (111087951317697009454953539726051) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt79 : (241708725678 : Int) * 1010658542298649812328398192640000 ≤ (222175902631948066209635737858641 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (222175902631948066209635737858641 : Int) * 1099511627776 < ((241708725678 : Int)+1) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P02AtanValue.lo))) = N3.frac (241708725678) 1099511627776 := root129_rdn_cert (241708725678 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (505329271149324906164199096320000 : Nat) := by decide +kernel
  have hInt83 : ((241708725683 : Int)-1) * 505329271149324906164199096320000 < (111087951317697009454953539726051 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (111087951317697009454953539726051 : Int) * 1099511627776 ≤ (241708725683 : Int) * 505329271149324906164199096320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P02AtanValue.hi))) = N3.frac (241708725683) 1099511627776 := root129_rup_cert (241708725683 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P02.g.lo = N3.frac (120854362839) (549755813888) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (241708725678 : Int) * 549755813888 = (120854362839 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P02AtanValue.lo))) = q11EdgeS005G000082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P02.g.hi = N3.frac (241708725683) (1099511627776) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (241708725683 : Int) * 1099511627776 = (241708725683 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P02AtanValue.hi))) = q11EdgeS005G000082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P02.l.lo = N3.frac (927819005933) (2199023255552) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (927819005933 : Int) * 2199023255552 = (927819005933 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.lo) = q11EdgeS005G000082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P02.l.hi = N3.frac (463909502967) (1099511627776) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (463909502967 : Int) * 1099511627776 = (463909502967 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P02LogValue.hi) = q11EdgeS005G000082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P02.a.lo = N3.frac (873688961525) (1099511627776) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (873688961525 : Int) * 1099511627776 = (873688961525 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P02AtanValue.lo = q11EdgeS005G000082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P02.a.hi = N3.frac (109211120191) (137438953472) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (109211120191 : Int) * 137438953472 = (109211120191 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P02AtanValue.hi = q11EdgeS005G000082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P02_exact : edge (q11EdgeS005G000082X - pinnedEdge 2) q11EdgeS005G000082Y = q11EdgeS005G000082P02 := by
  rw [q11EdgeS005G000082P02U_exact]
  exact q11EdgeS005G000082P02AtU_exact

end Li2Lean.P0.Q11Data
end
