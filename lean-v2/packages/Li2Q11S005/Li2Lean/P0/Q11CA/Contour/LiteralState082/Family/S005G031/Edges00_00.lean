/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G031.Coordinates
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

def q11EdgeS005G031082P00U : Rat := ((-132287737229342987889 : Rat) / 455325664616049445000)
def q11EdgeS005G031082P00LogArgument : Rat := ((62135777641728935003088281104854000676321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082P00AtanArgument : Rat := ((-132287737229342987889 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082P00U_exact : q11EdgeS005G031082X - pinnedEdge 0 = q11EdgeS005G031082P00U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (8 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (-132287737229342987889 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 0) = N3.frac (-132287737229342987889) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P00U = N3.frac (-132287737229342987889) (455325664616049445000) := by simp only [q11EdgeS005G031082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-132287737229342987889 : Int) * 455325664616049445000 = (-132287737229342987889 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 0) = q11EdgeS005G031082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P00LogArgument_exact : q11EdgeS005G031082P00U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P00LogArgument := by
  have hBridge1 : q11EdgeS005G031082P00U = N3.frac (-132287737229342987889) (455325664616049445000) := by simp only [q11EdgeS005G031082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-132287737229342987889 : Int) * (-132287737229342987889 : Int) * (207321460858047141582429878684808025000000 : Int) = (17500045421259698781906640479854000676321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P00U * q11EdgeS005G031082P00U) = N3.frac (17500045421259698781906640479854000676321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00U ^ 2) = (q11EdgeS005G031082P00U * q11EdgeS005G031082P00U) := pow_two q11EdgeS005G031082P00U
  have hBridge8 : (q11EdgeS005G031082P00U ^ 2) = N3.frac (17500045421259698781906640479854000676321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42254340473125000 : Int) * (42254340473125000 : Int) * (8292858434321885663297195147392321 : Int) = (1785429288818769448847265625000000 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G031082Y * q11EdgeS005G031082Y) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G031082Y ^ 2) = (q11EdgeS005G031082Y * q11EdgeS005G031082Y) := pow_two q11EdgeS005G031082Y
  have hBridge16 : (q11EdgeS005G031082Y ^ 2) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := hBridge15.trans hBridge14
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((17500045421259698781906640479854000676321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (62135777641728935003088281104854000676321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P00U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (62135777641728935003088281104854000676321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P00LogArgument = N3.frac (62135777641728935003088281104854000676321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62135777641728935003088281104854000676321 : Int) * 207321460858047141582429878684808025000000 = (62135777641728935003088281104854000676321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P00U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P00AtanArgument_exact : q11EdgeS005G031082P00U / q11EdgeS005G031082Y = q11EdgeS005G031082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P00U = N3.frac (-132287737229342987889) (455325664616049445000) := by simp only [q11EdgeS005G031082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-132287737229342987889 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (-132287737229342987889 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P00U / q11EdgeS005G031082Y) = N3.frac (-132287737229342987889) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P00AtanArgument = N3.frac (-132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-132287737229342987889 : Int) * 211271702365625000000 = (-132287737229342987889 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P00U / q11EdgeS005G031082Y) = q11EdgeS005G031082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P00LogK : Int := -2
def q11EdgeS005G031082P00LogDown : Rat := ((82382944987 : Rat) / 68719476736)
def q11EdgeS005G031082P00LogUp : Rat := ((1318127119793 : Rat) / 1099511627776)
def q11EdgeS005G031082P00LogY : Rat := ((13663468251 : Rat) / 151102421723)
theorem q11EdgeS005G031082P00LogK_exact : logRed q11EdgeS005G031082P00LogArgument = q11EdgeS005G031082P00LogK := by
  have hBridge1 : q11EdgeS005G031082P00LogArgument = N3.frac (62135777641728935003088281104854000676321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-90453215202301190577141980122097018341919 : Int) * 62135777641728935003088281104854000676321 + (27109498667086438050781052374730319694401 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P00LogArgument.num = (62135777641728935003088281104854000676321 : Int) ∧ q11EdgeS005G031082P00LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (-90453215202301190577141980122097018341919) (27109498667086438050781052374730319694401) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 62135777641728935003088281104854000676321 := by decide +kernel
  have hInt6 : (62135777641728935003088281104854000676321 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 62135777641728935003088281104854000676321 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62135777641728935003088281104854000676321 : Int) * 4 * (51830365214511785395607469671202006250000 : Int) = (62135777641728935003088281104854000676321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P00LogArgument / pow2z (-2 : Int)) = N3.frac (62135777641728935003088281104854000676321) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (51830365214511785395607469671202006250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (62135777641728935003088281104854000676321 : Int) * 3 ≤ (4 : Int) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082P00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (51830365214511785395607469671202006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 51830365214511785395607469671202006250000 ≤ (62135777641728935003088281104854000676321 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082P00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (135 : Int) - 137 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 62135777641728935003088281104854000676321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G031082P00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G031082P00LogDown_exact : rdn (q11EdgeS005G031082P00LogArgument / pow2z q11EdgeS005G031082P00LogK) = q11EdgeS005G031082P00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G031082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G031082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G031082P00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G031082P00LogArgument = N3.frac (62135777641728935003088281104854000676321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (62135777641728935003088281104854000676321 : Int) * 4 * (51830365214511785395607469671202006250000 : Int) = (62135777641728935003088281104854000676321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P00LogArgument / pow2z q11EdgeS005G031082P00LogK) = N3.frac (62135777641728935003088281104854000676321) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (51830365214511785395607469671202006250000 : Nat) := by decide +kernel
  have hInt18 : (1318127119792 : Int) * 51830365214511785395607469671202006250000 ≤ (62135777641728935003088281104854000676321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (62135777641728935003088281104854000676321 : Int) * 1099511627776 < ((1318127119792 : Int)+1) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G031082P00LogArgument / pow2z q11EdgeS005G031082P00LogK)) = N3.frac (1318127119792) 1099511627776 := root129_rdn_cert (1318127119792 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P00LogDown = N3.frac (82382944987) (68719476736) := by simp only [q11EdgeS005G031082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1318127119792 : Int) * 68719476736 = (82382944987 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G031082P00LogArgument / pow2z q11EdgeS005G031082P00LogK)) = q11EdgeS005G031082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G031082P00LogUp_exact : rup (q11EdgeS005G031082P00LogArgument / pow2z q11EdgeS005G031082P00LogK) = q11EdgeS005G031082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G031082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G031082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G031082P00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G031082P00LogArgument = N3.frac (62135777641728935003088281104854000676321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62135777641728935003088281104854000676321 : Int) * 4 * (51830365214511785395607469671202006250000 : Int) = (62135777641728935003088281104854000676321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P00LogArgument / pow2z q11EdgeS005G031082P00LogK) = N3.frac (62135777641728935003088281104854000676321) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (51830365214511785395607469671202006250000 : Nat) := by decide +kernel
  have hInt25 : ((1318127119793 : Int)-1) * 51830365214511785395607469671202006250000 < (62135777641728935003088281104854000676321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (62135777641728935003088281104854000676321 : Int) * 1099511627776 ≤ (1318127119793 : Int) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G031082P00LogArgument / pow2z q11EdgeS005G031082P00LogK)) = N3.frac (1318127119793) 1099511627776 := root129_rup_cert (1318127119793 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G031082P00LogUp = N3.frac (1318127119793) (1099511627776) := by simp only [q11EdgeS005G031082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1318127119793 : Int) * 1099511627776 = (1318127119793 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G031082P00LogArgument / pow2z q11EdgeS005G031082P00LogK)) = q11EdgeS005G031082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G031082P00LogY_exact : logCoordinate q11EdgeS005G031082P00LogDown = q11EdgeS005G031082P00LogY := by
  have hBridge1 : q11EdgeS005G031082P00LogDown = N3.frac (82382944987) (68719476736) := by simp only [q11EdgeS005G031082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((82382944987 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (13663468251 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P00LogDown - (1 : Rat)) = N3.frac (13663468251) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((82382944987 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (151102421723 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P00LogDown + (1 : Rat)) = N3.frac (151102421723) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13663468251 : Int) * 68719476736 * (151102421723 : Int) = (13663468251 : Int) * 68719476736 * (151102421723 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P00LogDown - (1 : Rat)) / (q11EdgeS005G031082P00LogDown + (1 : Rat))) = N3.frac (13663468251) (151102421723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P00LogDown = ((q11EdgeS005G031082P00LogDown - (1 : Rat)) / (q11EdgeS005G031082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P00LogDown = N3.frac (13663468251) (151102421723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13663468251 : Int) * 151102421723 = (13663468251 : Int) * 151102421723 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P00LogDown = q11EdgeS005G031082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P00LogH0 : Rat := ((2395316436022864524674230791791919499930831826529415846297512196429542436659422837593174702526328305125530703593388 : Rat) / 2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865)
def q11EdgeS005G031082P00LogH1 : Rat := ((105140501342618271120134039313712008478097579549356693073881477428257641901329817639956829569 : Rat) / 313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555)
def q11EdgeS005G031082P00LogH2 : Rat := ((921859091411068410834665519493398189425537315729024187288125430796128 : Rat) / 4582360773237952579330831648099159296492805224119438500986655381128265)
def q11EdgeS005G031082P00LogH3 : Rat := ((5770985314309162483981321393990357820805009095 : Rat) / 40139912787369819130362138704371208828033528957)
def q11EdgeS005G031082P00LogH4 : Rat := ((252831573637923530167028 : Rat) / 2260362243204978886584171)
def q11EdgeS005G031082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P00LogP1 : Rat := ((186690364646084999001 : Rat) / 22831941850555342288729)
def q11EdgeS005G031082P00LogP2 : Rat := ((34853292251688183694298478662122170998001 : Rat) / 521297568667140508186521281874950764000435441)
def q11EdgeS005G031082P00LogP3 : Rat := ((6506773839584235918000968908772158191900072628147427257997001 : Rat) / 11902235774644032673586575709348465705176117465245294807757546444489)
def q11EdgeS005G031082P00LogP4 : Rat := ((1214751980781587581840989035268361321252498296125652230707440012062076560345996001 : Rat) / 271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481)
def q11EdgeS005G031082P00LogP5 : Rat := ((226782490246668622441508817127188619340361020821405206409280177007123265363256121810362706520434995001 : Rat) / 6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649)
def q11EdgeS005G031082P00LogP6 : Rat := ((42338105799497779895447038952384547935861789685015436392420572205800254962311215678108142014280506208777770295306524994001 : Rat) / 141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121)
theorem q11EdgeS005G031082P00LogH6_exact : hsum (q11EdgeS005G031082P00LogY ^ 2) 6 0 = q11EdgeS005G031082P00LogH6 := by
  have hBridge1 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge8 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P00LogH5_exact : hsum (q11EdgeS005G031082P00LogY ^ 2) 5 1 = q11EdgeS005G031082P00LogH5 := by
  have hBridge1 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge8 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (186690364646084999001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22831941850555342288729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH6)) = q11EdgeS005G031082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 5 0 q11EdgeS005G031082P00LogH6 q11EdgeS005G031082P00LogH5 q11EdgeS005G031082P00LogH6_exact hBridge32
theorem q11EdgeS005G031082P00LogH4_exact : hsum (q11EdgeS005G031082P00LogY ^ 2) 4 2 = q11EdgeS005G031082P00LogH4 := by
  have hBridge1 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge8 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P00LogH4 = N3.frac (252831573637923530167028) (2260362243204978886584171) := by simp only [q11EdgeS005G031082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (251151360356108765176019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (186690364646084999001 : Int) * (1 : Int) * (251151360356108765176019 : Int) = (186690364646084999001 : Int) * 22831941850555342288729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH5) = N3.frac (186690364646084999001) (251151360356108765176019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (251151360356108765176019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2260362243204978886584171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 251151360356108765176019 + (186690364646084999001 : Int) * 9) * (2260362243204978886584171 : Int) = (252831573637923530167028 : Int) * 9 * 251151360356108765176019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH5)) = N3.frac (252831573637923530167028) (2260362243204978886584171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2260362243204978886584171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2260362243204978886584171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (252831573637923530167028 : Int) * 2260362243204978886584171 = (252831573637923530167028 : Int) * 2260362243204978886584171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH5)) = q11EdgeS005G031082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 4 1 q11EdgeS005G031082P00LogH5 q11EdgeS005G031082P00LogH4 q11EdgeS005G031082P00LogH5_exact hBridge32
theorem q11EdgeS005G031082P00LogH3_exact : hsum (q11EdgeS005G031082P00LogY ^ 2) 3 3 = q11EdgeS005G031082P00LogH3 := by
  have hBridge1 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge8 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P00LogH3 = N3.frac (5770985314309162483981321393990357820805009095) (40139912787369819130362138704371208828033528957) := by simp only [q11EdgeS005G031082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P00LogH4 = N3.frac (252831573637923530167028) (2260362243204978886584171) := by simp only [q11EdgeS005G031082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2260362243204978886584171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5734273255338545590051734100624458404004789851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (186690364646084999001 : Int) * (252831573637923530167028 : Int) * (5734273255338545590051734100624458404004789851 : Int) = (5244579852945270561369613337985630971459892 : Int) * 22831941850555342288729 * 2260362243204978886584171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH4) = N3.frac (5244579852945270561369613337985630971459892) (5734273255338545590051734100624458404004789851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5734273255338545590051734100624458404004789851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40139912787369819130362138704371208828033528957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5734273255338545590051734100624458404004789851 + (5244579852945270561369613337985630971459892 : Int) * 7) * (40139912787369819130362138704371208828033528957 : Int) = (5770985314309162483981321393990357820805009095 : Int) * 7 * 5734273255338545590051734100624458404004789851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH4)) = N3.frac (5770985314309162483981321393990357820805009095) (40139912787369819130362138704371208828033528957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40139912787369819130362138704371208828033528957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40139912787369819130362138704371208828033528957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5770985314309162483981321393990357820805009095 : Int) * 40139912787369819130362138704371208828033528957 = (5770985314309162483981321393990357820805009095 : Int) * 40139912787369819130362138704371208828033528957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH4)) = q11EdgeS005G031082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 3 2 q11EdgeS005G031082P00LogH4 q11EdgeS005G031082P00LogH3 q11EdgeS005G031082P00LogH4_exact hBridge32
theorem q11EdgeS005G031082P00LogH2_exact : hsum (q11EdgeS005G031082P00LogY ^ 2) 2 4 = q11EdgeS005G031082P00LogH2 := by
  have hBridge1 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge8 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P00LogH2 = N3.frac (921859091411068410834665519493398189425537315729024187288125430796128) (4582360773237952579330831648099159296492805224119438500986655381128265) := by simp only [q11EdgeS005G031082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P00LogH3 = N3.frac (5770985314309162483981321393990357820805009095) (40139912787369819130362138704371208828033528957) := by simp only [q11EdgeS005G031082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40139912787369819130362138704371208828033528957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (916472154647590515866166329619831859298561044823887700197331076225653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (186690364646084999001 : Int) * (5770985314309162483981321393990357820805009095 : Int) * (916472154647590515866166329619831859298561044823887700197331076225653 : Int) = (1077387352695578993699837974713266025395254181027297418158870914095 : Int) * 22831941850555342288729 * 40139912787369819130362138704371208828033528957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH3) = N3.frac (1077387352695578993699837974713266025395254181027297418158870914095) (916472154647590515866166329619831859298561044823887700197331076225653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (916472154647590515866166329619831859298561044823887700197331076225653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4582360773237952579330831648099159296492805224119438500986655381128265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 916472154647590515866166329619831859298561044823887700197331076225653 + (1077387352695578993699837974713266025395254181027297418158870914095 : Int) * 5) * (4582360773237952579330831648099159296492805224119438500986655381128265 : Int) = (921859091411068410834665519493398189425537315729024187288125430796128 : Int) * 5 * 916472154647590515866166329619831859298561044823887700197331076225653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH3)) = N3.frac (921859091411068410834665519493398189425537315729024187288125430796128) (4582360773237952579330831648099159296492805224119438500986655381128265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4582360773237952579330831648099159296492805224119438500986655381128265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4582360773237952579330831648099159296492805224119438500986655381128265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (921859091411068410834665519493398189425537315729024187288125430796128 : Int) * 4582360773237952579330831648099159296492805224119438500986655381128265 = (921859091411068410834665519493398189425537315729024187288125430796128 : Int) * 4582360773237952579330831648099159296492805224119438500986655381128265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH3)) = q11EdgeS005G031082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 2 3 q11EdgeS005G031082P00LogH3 q11EdgeS005G031082P00LogH2 q11EdgeS005G031082P00LogH3_exact hBridge32
theorem q11EdgeS005G031082P00LogH1_exact : hsum (q11EdgeS005G031082P00LogY ^ 2) 1 5 = q11EdgeS005G031082P00LogH1 := by
  have hBridge1 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge8 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P00LogH1 = N3.frac (105140501342618271120134039313712008478097579549356693073881477428257641901329817639956829569) (313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555) := by simp only [q11EdgeS005G031082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P00LogH2 = N3.frac (921859091411068410834665519493398189425537315729024187288125430796128) (4582360773237952579330831648099159296492805224119438500986655381128265) := by simp only [q11EdgeS005G031082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4582360773237952579330831648099159296492805224119438500986655381128265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (104624194712834748223931014859071221078141012066526309265022580058706423995432804479412825185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (186690364646084999001 : Int) * (921859091411068410834665519493398189425537315729024187288125430796128 : Int) * (104624194712834748223931014859071221078141012066526309265022580058706423995432804479412825185 : Int) = (172102209927840965401008151546929133318855827610127936286299123183739301965671053514668128 : Int) * 22831941850555342288729 * 4582360773237952579330831648099159296492805224119438500986655381128265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH2) = N3.frac (172102209927840965401008151546929133318855827610127936286299123183739301965671053514668128) (104624194712834748223931014859071221078141012066526309265022580058706423995432804479412825185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104624194712834748223931014859071221078141012066526309265022580058706423995432804479412825185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 104624194712834748223931014859071221078141012066526309265022580058706423995432804479412825185 + (172102209927840965401008151546929133318855827610127936286299123183739301965671053514668128 : Int) * 3) * (313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555 : Int) = (105140501342618271120134039313712008478097579549356693073881477428257641901329817639956829569 : Int) * 3 * 104624194712834748223931014859071221078141012066526309265022580058706423995432804479412825185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH2)) = N3.frac (105140501342618271120134039313712008478097579549356693073881477428257641901329817639956829569) (313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105140501342618271120134039313712008478097579549356693073881477428257641901329817639956829569 : Int) * 313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555 = (105140501342618271120134039313712008478097579549356693073881477428257641901329817639956829569 : Int) * 313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH2)) = q11EdgeS005G031082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 1 4 q11EdgeS005G031082P00LogH2 q11EdgeS005G031082P00LogH1 q11EdgeS005G031082P00LogH2_exact hBridge32
theorem q11EdgeS005G031082P00LogH0_exact : hsum (q11EdgeS005G031082P00LogY ^ 2) 0 6 = q11EdgeS005G031082P00LogH0 := by
  have hBridge1 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge8 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P00LogH0 = N3.frac (2395316436022864524674230791791919499930831826529415846297512196429542436659422837593174702526328305125530703593388) (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865) := by simp only [q11EdgeS005G031082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P00LogH1 = N3.frac (105140501342618271120134039313712008478097579549356693073881477428257641901329817639956829569) (313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555) := by simp only [q11EdgeS005G031082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (186690364646084999001 : Int) * (105140501342618271120134039313712008478097579549356693073881477428257641901329817639956829569 : Int) * (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 : Int) = (6542906178241864817792892127881117664977613625587245069775282996256860338589719452082817475668531175256830753523 : Int) * 22831941850555342288729 * 313872584138504244671793044577213663234423036199578927795067740176119271986298413438238475555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH1) = N3.frac (6542906178241864817792892127881117664977613625587245069775282996256860338589719452082817475668531175256830753523) (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 + (6542906178241864817792892127881117664977613625587245069775282996256860338589719452082817475668531175256830753523 : Int) * 1) * (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 : Int) = (2395316436022864524674230791791919499930831826529415846297512196429542436659422837593174702526328305125530703593388 : Int) * 1 * 2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH1)) = N3.frac (2395316436022864524674230791791919499930831826529415846297512196429542436659422837593174702526328305125530703593388) (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2395316436022864524674230791791919499930831826529415846297512196429542436659422837593174702526328305125530703593388 : Int) * 2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 = (2395316436022864524674230791791919499930831826529415846297512196429542436659422837593174702526328305125530703593388 : Int) * 2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P00LogY ^ 2) * q11EdgeS005G031082P00LogH1)) = q11EdgeS005G031082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 0 5 q11EdgeS005G031082P00LogH1 q11EdgeS005G031082P00LogH0 q11EdgeS005G031082P00LogH1_exact hBridge32
theorem q11EdgeS005G031082P00LogP0_exact : (q11EdgeS005G031082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P00LogP0 := by
  have hBridge1 : q11EdgeS005G031082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P00LogP1_exact : (q11EdgeS005G031082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P00LogP1 := by
  have hBridge1 : q11EdgeS005G031082P00LogP1 = N3.frac (186690364646084999001) (22831941850555342288729) := by simp only [q11EdgeS005G031082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge10 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (186690364646084999001 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 1 * 22831941850555342288729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P00LogP0 * (q11EdgeS005G031082P00LogY ^ 2)) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (186690364646084999001 : Int) * 22831941850555342288729 = (186690364646084999001 : Int) * 22831941850555342288729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P00LogP0 * (q11EdgeS005G031082P00LogY ^ 2)) = q11EdgeS005G031082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 0 q11EdgeS005G031082P00LogP0 q11EdgeS005G031082P00LogP1 q11EdgeS005G031082P00LogP0_exact hBridge19
theorem q11EdgeS005G031082P00LogP2_exact : (q11EdgeS005G031082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P00LogP2 := by
  have hBridge1 : q11EdgeS005G031082P00LogP2 = N3.frac (34853292251688183694298478662122170998001) (521297568667140508186521281874950764000435441) := by simp only [q11EdgeS005G031082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P00LogP1 = N3.frac (186690364646084999001) (22831941850555342288729) := by simp only [q11EdgeS005G031082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge10 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge9.trans hBridge8
  have hInt11 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (521297568667140508186521281874950764000435441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (186690364646084999001 : Int) * (186690364646084999001 : Int) * (521297568667140508186521281874950764000435441 : Int) = (34853292251688183694298478662122170998001 : Int) * 22831941850555342288729 * 22831941850555342288729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P00LogP1 * (q11EdgeS005G031082P00LogY ^ 2)) = N3.frac (34853292251688183694298478662122170998001) (521297568667140508186521281874950764000435441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521297568667140508186521281874950764000435441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (521297568667140508186521281874950764000435441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34853292251688183694298478662122170998001 : Int) * 521297568667140508186521281874950764000435441 = (34853292251688183694298478662122170998001 : Int) * 521297568667140508186521281874950764000435441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P00LogP1 * (q11EdgeS005G031082P00LogY ^ 2)) = q11EdgeS005G031082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 1 q11EdgeS005G031082P00LogP1 q11EdgeS005G031082P00LogP2 q11EdgeS005G031082P00LogP1_exact hBridge19
theorem q11EdgeS005G031082P00LogP3_exact : (q11EdgeS005G031082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P00LogP3 := by
  have hBridge1 : q11EdgeS005G031082P00LogP3 = N3.frac (6506773839584235918000968908772158191900072628147427257997001) (11902235774644032673586575709348465705176117465245294807757546444489) := by simp only [q11EdgeS005G031082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P00LogP2 = N3.frac (34853292251688183694298478662122170998001) (521297568667140508186521281874950764000435441) := by simp only [q11EdgeS005G031082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge10 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge9.trans hBridge8
  have hInt11 : (521297568667140508186521281874950764000435441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11902235774644032673586575709348465705176117465245294807757546444489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34853292251688183694298478662122170998001 : Int) * (186690364646084999001 : Int) * (11902235774644032673586575709348465705176117465245294807757546444489 : Int) = (6506773839584235918000968908772158191900072628147427257997001 : Int) * 521297568667140508186521281874950764000435441 * 22831941850555342288729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P00LogP2 * (q11EdgeS005G031082P00LogY ^ 2)) = N3.frac (6506773839584235918000968908772158191900072628147427257997001) (11902235774644032673586575709348465705176117465245294807757546444489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11902235774644032673586575709348465705176117465245294807757546444489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11902235774644032673586575709348465705176117465245294807757546444489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6506773839584235918000968908772158191900072628147427257997001 : Int) * 11902235774644032673586575709348465705176117465245294807757546444489 = (6506773839584235918000968908772158191900072628147427257997001 : Int) * 11902235774644032673586575709348465705176117465245294807757546444489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P00LogP2 * (q11EdgeS005G031082P00LogY ^ 2)) = q11EdgeS005G031082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 2 q11EdgeS005G031082P00LogP2 q11EdgeS005G031082P00LogP3 q11EdgeS005G031082P00LogP2_exact hBridge19
theorem q11EdgeS005G031082P00LogP4_exact : (q11EdgeS005G031082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P00LogP4 := by
  have hBridge1 : q11EdgeS005G031082P00LogP4 = N3.frac (1214751980781587581840989035268361321252498296125652230707440012062076560345996001) (271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481) := by simp only [q11EdgeS005G031082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P00LogP3 = N3.frac (6506773839584235918000968908772158191900072628147427257997001) (11902235774644032673586575709348465705176117465245294807757546444489) := by simp only [q11EdgeS005G031082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge10 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge9.trans hBridge8
  have hInt11 : (11902235774644032673586575709348465705176117465245294807757546444489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6506773839584235918000968908772158191900072628147427257997001 : Int) * (186690364646084999001 : Int) * (271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481 : Int) = (1214751980781587581840989035268361321252498296125652230707440012062076560345996001 : Int) * 11902235774644032673586575709348465705176117465245294807757546444489 * 22831941850555342288729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P00LogP3 * (q11EdgeS005G031082P00LogY ^ 2)) = N3.frac (1214751980781587581840989035268361321252498296125652230707440012062076560345996001) (271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1214751980781587581840989035268361321252498296125652230707440012062076560345996001 : Int) * 271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481 = (1214751980781587581840989035268361321252498296125652230707440012062076560345996001 : Int) * 271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P00LogP3 * (q11EdgeS005G031082P00LogY ^ 2)) = q11EdgeS005G031082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 3 q11EdgeS005G031082P00LogP3 q11EdgeS005G031082P00LogP4 q11EdgeS005G031082P00LogP3_exact hBridge19
theorem q11EdgeS005G031082P00LogP5_exact : (q11EdgeS005G031082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P00LogP5 := by
  have hBridge1 : q11EdgeS005G031082P00LogP5 = N3.frac (226782490246668622441508817127188619340361020821405206409280177007123265363256121810362706520434995001) (6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649) := by simp only [q11EdgeS005G031082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P00LogP4 = N3.frac (1214751980781587581840989035268361321252498296125652230707440012062076560345996001) (271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481) := by simp only [q11EdgeS005G031082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge10 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge9.trans hBridge8
  have hInt11 : (271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1214751980781587581840989035268361321252498296125652230707440012062076560345996001 : Int) * (186690364646084999001 : Int) * (6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649 : Int) = (226782490246668622441508817127188619340361020821405206409280177007123265363256121810362706520434995001 : Int) * 271751155098272073308911726906678496306859771601367037052006701451185516871254037608864481 * 22831941850555342288729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P00LogP4 * (q11EdgeS005G031082P00LogY ^ 2)) = N3.frac (226782490246668622441508817127188619340361020821405206409280177007123265363256121810362706520434995001) (6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (226782490246668622441508817127188619340361020821405206409280177007123265363256121810362706520434995001 : Int) * 6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649 = (226782490246668622441508817127188619340361020821405206409280177007123265363256121810362706520434995001 : Int) * 6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P00LogP4 * (q11EdgeS005G031082P00LogY ^ 2)) = q11EdgeS005G031082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 4 q11EdgeS005G031082P00LogP4 q11EdgeS005G031082P00LogP5 q11EdgeS005G031082P00LogP4_exact hBridge19
theorem q11EdgeS005G031082P00LogP6_exact : (q11EdgeS005G031082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P00LogP6 := by
  have hBridge1 : q11EdgeS005G031082P00LogP6 = N3.frac (42338105799497779895447038952384547935861789685015436392420572205800254962311215678108142014280506208777770295306524994001) (141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121) := by simp only [q11EdgeS005G031082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P00LogP5 = N3.frac (226782490246668622441508817127188619340361020821405206409280177007123265363256121810362706520434995001) (6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649) := by simp only [q11EdgeS005G031082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge10 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge9.trans hBridge8
  have hInt11 : (6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (226782490246668622441508817127188619340361020821405206409280177007123265363256121810362706520434995001 : Int) * (186690364646084999001 : Int) * (141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121 : Int) = (42338105799497779895447038952384547935861789685015436392420572205800254962311215678108142014280506208777770295306524994001 : Int) * 6204606571024993921705033505620878914976244708841113249942173801125417081352813293872965935196518893377334734649 * 22831941850555342288729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P00LogP5 * (q11EdgeS005G031082P00LogY ^ 2)) = N3.frac (42338105799497779895447038952384547935861789685015436392420572205800254962311215678108142014280506208777770295306524994001) (141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42338105799497779895447038952384547935861789685015436392420572205800254962311215678108142014280506208777770295306524994001 : Int) * 141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121 = (42338105799497779895447038952384547935861789685015436392420572205800254962311215678108142014280506208777770295306524994001 : Int) * 141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P00LogP5 * (q11EdgeS005G031082P00LogY ^ 2)) = q11EdgeS005G031082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00LogY ^ 2) 5 q11EdgeS005G031082P00LogP5 q11EdgeS005G031082P00LogP6 q11EdgeS005G031082P00LogP5_exact hBridge19
def q11EdgeS005G031082P00LogPositive : QI := ⟨((-1324854982447 : Rat) / 1099511627776), ((-1324854982445 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082P00LogPositive_exact : logPos q11EdgeS005G031082P00LogArgument q11EdgeS005G031082P00LogK = q11EdgeS005G031082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P00LogArgument q11EdgeS005G031082P00LogK q11EdgeS005G031082P00LogDown q11EdgeS005G031082P00LogUp q11EdgeS005G031082P00LogY q11EdgeS005G031082P00LogH0 q11EdgeS005G031082P00LogP6 q11EdgeS005G031082P00LogPositive
    q11EdgeS005G031082P00LogDown_exact q11EdgeS005G031082P00LogUp_exact q11EdgeS005G031082P00LogY_exact q11EdgeS005G031082P00LogH0_exact q11EdgeS005G031082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P00LogDown = N3.frac (82382944987) (68719476736) := by simp only [q11EdgeS005G031082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P00LogUp = N3.frac (1318127119793) (1099511627776) := by simp only [q11EdgeS005G031082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P00LogY = N3.frac (13663468251) (151102421723) := by simp only [q11EdgeS005G031082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P00LogH0 = N3.frac (2395316436022864524674230791791919499930831826529415846297512196429542436659422837593174702526328305125530703593388) (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865) := by simp only [q11EdgeS005G031082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P00LogP6 = N3.frac (42338105799497779895447038952384547935861789685015436392420572205800254962311215678108142014280506208777770295306524994001) (141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121) := by simp only [q11EdgeS005G031082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (82382944987 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (151102421723 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 151102421723 ≤ (13663468251 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G031082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13663468251 : Int) * (2395316436022864524674230791791919499930831826529415846297512196429542436659422837593174702526328305125530703593388 : Int) * (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 : Int) = (32728330074696882142960558541495483485652717357805012933462353796200328641753202441438671802264856288685329338073948551524388 : Int) * 151102421723 * 2388773529844622659856437899664038382265854212903828601227736913433285576320833118141091885050659773950273872839865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0) = N3.frac (32728330074696882142960558541495483485652717357805012933462353796200328641753202441438671802264856288685329338073948551524388) (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (32728330074696882142960558541495483485652717357805012933462353796200328641753202441438671802264856288685329338073948551524388 : Int) * (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 : Int) = (65456660149393764285921117082990966971305434715610025866924707592400657283506404882877343604529712577370658676147897103048776 : Int) * 1 * 360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) = N3.frac (65456660149393764285921117082990966971305434715610025866924707592400657283506404882877343604529712577370658676147897103048776) (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21405655072430668480972166322049433910717191158600615070633883107080360950770429237152075376679424210519948908779734298215778350866001620458561483 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13663468251 : Int) * (42338105799497779895447038952384547935861789685015436392420572205800254962311215678108142014280506208777770295306524994001 : Int) * (21405655072430668480972166322049433910717191158600615070633883107080360950770429237152075376679424210519948908779734298215778350866001620458561483 : Int) = (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251 : Int) * 151102421723 * 141663216435216236530788790672580542269679842506441964543217628143324161584062643257547702041600217871049143468132807552803925558471121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) = N3.frac (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251) (21405655072430668480972166322049433910717191158600615070633883107080360950770429237152075376679424210519948908779734298215778350866001620458561483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (151102421723 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (13663468251 : Int) * (13663468251 : Int) * (22831941850555342288729 : Int) = (186690364646084999001 : Int) * 151102421723 * 151102421723 := by decide +kernel
  have hBridge36 : (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) = N3.frac (186690364646084999001) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G031082P00LogY ^ 2) = (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogY) := pow_two q11EdgeS005G031082P00LogY
  have hBridge38 : (q11EdgeS005G031082P00LogY ^ 2) = N3.frac (186690364646084999001) (22831941850555342288729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 22831941850555342288729 - (186690364646084999001 : Int) * 1) * (22831941850555342288729 : Int) = (22645251485909257289728 : Int) * 1 * 22831941850555342288729 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2)) = N3.frac (22645251485909257289728) (22831941850555342288729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (21405655072430668480972166322049433910717191158600615070633883107080360950770429237152075376679424210519948908779734298215778350866001620458561483 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (22831941850555342288729 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (21230627053477335344354796520121249351788101083825067047077784256114871778704946709330313116014190396595031421111573370054838734512209488045408256 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22645251485909257289728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251 : Int) * 22831941850555342288729 * (21230627053477335344354796520121249351788101083825067047077784256114871778704946709330313116014190396595031421111573370054838734512209488045408256 : Int) = (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251 : Int) * 21405655072430668480972166322049433910717191158600615070633883107080360950770429237152075376679424210519948908779734298215778350866001620458561483 * (22645251485909257289728 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))) = N3.frac (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251) (21230627053477335344354796520121249351788101083825067047077784256114871778704946709330313116014190396595031421111573370054838734512209488045408256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (21230627053477335344354796520121249351788101083825067047077784256114871778704946709330313116014190396595031421111573370054838734512209488045408256 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251 : Int) * (10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128 : Int) = (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251 : Int) * 1 * 21230627053477335344354796520121249351788101083825067047077784256114871778704946709330313116014190396595031421111573370054838734512209488045408256 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2)))) = N3.frac (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251) (10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G031082P00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G031082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G031082P00LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G031082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1318127119793 : Int) * 68719476736 - (82382944987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G031082P00LogUp - q11EdgeS005G031082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1318127119792 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (82382944987 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1318127119792 : Int) = (1 : Int) * 1099511627776 * (82382944987 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G031082P00LogUp - q11EdgeS005G031082P00LogDown) / q11EdgeS005G031082P00LogDown) = N3.frac (1) (1318127119792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((65456660149393764285921117082990966971305434715610025866924707592400657283506404882877343604529712577370658676147897103048776 : Int) * 10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128 - (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251 : Int) * 360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395) * (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) = (105877323607876498158356609493577402190283279892746133299695708630759948283547659945639128192212610091652592244429675722463545686409945457660488547 : Int) * 360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 * 10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) = N3.frac (105877323607876498158356609493577402190283279892746133299695708630759948283547659945639128192212610091652592244429675722463545686409945457660488547) (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G031082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((105877323607876498158356609493577402190283279892746133299695708630759948283547659945639128192212610091652592244429675722463545686409945457660488547 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040) * (55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 : Int) = (-67090977381914785773894264887491600302814743722030102095349625205341750633962423188296477474487786277451024434909629297534586052359012132561131882215945891065869 : Int) * 583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) + ((q11EdgeS005G031082P00LogK : Rat) * L2.hi)) = N3.frac (-67090977381914785773894264887491600302814743722030102095349625205341750633962423188296477474487786277451024434909629297534586052359012132561131882215945891065869) (55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((65456660149393764285921117082990966971305434715610025866924707592400657283506404882877343604529712577370658676147897103048776 : Int) * 10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128 + (578485364398916887346426716177866571464635147685247705592748465373204821725244496999044034156720885191843441944491598568670628962251 : Int) * 360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395) * (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) = (105877323607940131548440490351185509129062845215607243165941085878375150614738712476028905086882504935409831541800778501077439762252499226846336157 : Int) * 360949465307321499813429462151595887654393787581030537744022698658490660978723628568060347830617832382826132365197756876387395 * 10615313526738667672177398260060624675894050541912533523538892128057435889352473354665156558007095198297515710555786685027419367256104744022704128 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) = N3.frac (105877323607940131548440490351185509129062845215607243165941085878375150614738712476028905086882504935409831541800778501077439762252499226846336157) (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1318127119792 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((105877323607940131548440490351185509129062845215607243165941085878375150614738712476028905086882504935409831541800778501077439762252499226846336157 : Int) * 1318127119792 + (1 : Int) * 583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040) * (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) = (105877323608383064733870099617201609026646837824659732156902827909685970931944392607921774040174582222291799581103249355523923046354397220032517277 : Int) * 583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 * 1318127119792 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) + ((q11EdgeS005G031082P00LogUp - q11EdgeS005G031082P00LogDown) / q11EdgeS005G031082P00LogDown)) = N3.frac (105877323608383064733870099617201609026646837824659732156902827909685970931944392607921774040174582222291799581103249355523923046354397220032517277) (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G031082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((105877323608383064733870099617201609026646837824659732156902827909685970931944392607921774040174582222291799581103249355523923046354397220032517277 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040) * (55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 : Int) = (-67090977381866475820521197545537801982015576876658830239846975436651984576377087380842467102727346957873580877355922736934962936046452213420788706289911772237811 : Int) * 583842243970626721969756904303334357174172779805189343794639067043158973914386034506583610690390235906363364080568267676508065199085760921248727040 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) + ((q11EdgeS005G031082P00LogUp - q11EdgeS005G031082P00LogDown) / q11EdgeS005G031082P00LogDown)) + ((q11EdgeS005G031082P00LogK : Rat) * L2.lo)) = N3.frac (-67090977381866475820521197545537801982015576876658830239846975436651984576377087380842467102727346957873580877355922736934962936046452213420788706289911772237811) (55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1324854982447 : Int) * 55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 ≤ (-67090977381914785773894264887491600302814743722030102095349625205341750633962423188296477474487786277451024434909629297534586052359012132561131882215945891065869 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-67090977381914785773894264887491600302814743722030102095349625205341750633962423188296477474487786277451024434909629297534586052359012132561131882215945891065869 : Int) * 1099511627776 < ((-1324854982447 : Int)+1) * 55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) + ((q11EdgeS005G031082P00LogK : Rat) * L2.hi))) = N3.frac (-1324854982447) 1099511627776 := root129_rdn_cert (-1324854982447 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1324854982445 : Int)-1) * 55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 < (-67090977381866475820521197545537801982015576876658830239846975436651984576377087380842467102727346957873580877355922736934962936046452213420788706289911772237811 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-67090977381866475820521197545537801982015576876658830239846975436651984576377087380842467102727346957873580877355922736934962936046452213420788706289911772237811 : Int) * 1099511627776 ≤ (-1324854982445 : Int) * 55679535290777847477889719419797359197060850124854025248969942764583489791334727717073784894026778784405075462395502822542959709080291835904000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) + ((q11EdgeS005G031082P00LogUp - q11EdgeS005G031082P00LogDown) / q11EdgeS005G031082P00LogDown)) + ((q11EdgeS005G031082P00LogK : Rat) * L2.lo))) = N3.frac (-1324854982445) 1099511627776 := root129_rup_cert (-1324854982445 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G031082P00LogPositive.lo = N3.frac (-1324854982447) (1099511627776) := by simp only [q11EdgeS005G031082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G031082P00LogPositive.hi = N3.frac (-1324854982445) (1099511627776) := by simp only [q11EdgeS005G031082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1324854982447 : Int) * 1099511627776 = (-1324854982447 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) + ((q11EdgeS005G031082P00LogK : Rat) * L2.hi))) = q11EdgeS005G031082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1324854982445 : Int) * 1099511627776 = (-1324854982445 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P00LogY * q11EdgeS005G031082P00LogP6) / ((1 : Rat) - (q11EdgeS005G031082P00LogY ^ 2))))) + ((q11EdgeS005G031082P00LogUp - q11EdgeS005G031082P00LogDown) / q11EdgeS005G031082P00LogDown)) + ((q11EdgeS005G031082P00LogK : Rat) * L2.lo))) = q11EdgeS005G031082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G031082P00LogValue : QI := ⟨((-1324854982447 : Rat) / 1099511627776), ((-1324854982445 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082P00LogValue_exact : logI q11EdgeS005G031082P00LogArgument = q11EdgeS005G031082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P00LogArgument q11EdgeS005G031082P00LogK q11EdgeS005G031082P00LogPositive q11EdgeS005G031082P00LogValue q11EdgeS005G031082P00LogK_exact q11EdgeS005G031082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P00LogArgument = N3.frac (62135777641728935003088281104854000676321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (62135777641728935003088281104854000676321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P00LogPositive.lo = N3.frac (-1324854982447) (1099511627776) := by simp only [q11EdgeS005G031082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P00LogPositive.hi = N3.frac (-1324854982445) (1099511627776) := by simp only [q11EdgeS005G031082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P00LogValue.lo = N3.frac (-1324854982447) (1099511627776) := by simp only [q11EdgeS005G031082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P00LogValue.hi = N3.frac (-1324854982445) (1099511627776) := by simp only [q11EdgeS005G031082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1324854982447 : Int) * 1099511627776 = (-1324854982447 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P00LogPositive.lo = q11EdgeS005G031082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1324854982445 : Int) * 1099511627776 = (-1324854982445 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P00LogPositive.hi = q11EdgeS005G031082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P00AtanMagnitude : Rat := ((132287737229342987889 : Rat) / 211271702365625000000)
def q11EdgeS005G031082P00AtanReduced : Rat := ((132287737229342987889 : Rat) / 211271702365625000000)
def q11EdgeS005G031082P00AtanRatio : Rat := ((-104664158179503048444 : Rat) / 1241950021150528963667)
def q11EdgeS005G031082P00AtanDown : Rat := ((-92660297895 : Rat) / 1099511627776)
def q11EdgeS005G031082P00AtanUp : Rat := ((-46330148947 : Rat) / 549755813888)
def q11EdgeS005G031082P00AtanIndex : Nat := 3
theorem q11EdgeS005G031082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P00AtanArgument = q11EdgeS005G031082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P00AtanArgument = N3.frac (-132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-132287737229342987889 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P00AtanArgument) = N3.frac (132287737229342987889) (211271702365625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-132287737229342987889) (211271702365625000000))
  have hBridge8 : q11EdgeS005G031082P00AtanMagnitude = N3.frac (132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132287737229342987889 : Int) * 211271702365625000000 = (132287737229342987889 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P00AtanArgument) = q11EdgeS005G031082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P00AtanMagnitude = q11EdgeS005G031082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P00AtanMagnitude = N3.frac (132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (132287737229342987889 : Int) * 1 ≤ (1 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082P00AtanReduced = N3.frac (132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (132287737229342987889 : Int) * 211271702365625000000 = (132287737229342987889 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082P00AtanMagnitude = q11EdgeS005G031082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082P00AtanIndex_exact : atIdx q11EdgeS005G031082P00AtanReduced = q11EdgeS005G031082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P00AtanReduced = N3.frac (132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 211271702365625000000 ≤ (132287737229342987889 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 211271702365625000000 ≤ (132287737229342987889 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 211271702365625000000 ≤ (132287737229342987889 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G031082P00AtanIndex]
theorem q11EdgeS005G031082P00AtanRatio_exact : (q11EdgeS005G031082P00AtanReduced - (q11EdgeS005G031082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P00AtanReduced * ((q11EdgeS005G031082P00AtanIndex : Rat) / 4)) = q11EdgeS005G031082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P00AtanReduced = N3.frac (132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G031082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G031082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132287737229342987889 : Int) * 4 - (3 : Int) * 211271702365625000000) * (211271702365625000000 : Int) = (-26166039544875762111 : Int) * 211271702365625000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P00AtanReduced - ((q11EdgeS005G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-26166039544875762111) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (845086809462500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132287737229342987889 : Int) * (3 : Int) * (845086809462500000000 : Int) = (396863211688028963667 : Int) * 211271702365625000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P00AtanReduced * ((q11EdgeS005G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (396863211688028963667) (845086809462500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (845086809462500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (845086809462500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 845086809462500000000 + (396863211688028963667 : Int) * 1) * (845086809462500000000 : Int) = (1241950021150528963667 : Int) * 1 * 845086809462500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P00AtanReduced * ((q11EdgeS005G031082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1241950021150528963667) (845086809462500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (845086809462500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1241950021150528963667 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1241950021150528963667 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-26166039544875762111 : Int) * 845086809462500000000 * (1241950021150528963667 : Int) = (-104664158179503048444 : Int) * 211271702365625000000 * (1241950021150528963667 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P00AtanReduced - ((q11EdgeS005G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P00AtanReduced * ((q11EdgeS005G031082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-104664158179503048444) (1241950021150528963667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P00AtanRatio = N3.frac (-104664158179503048444) (1241950021150528963667) := by simp only [q11EdgeS005G031082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1241950021150528963667 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1241950021150528963667 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-104664158179503048444 : Int) * 1241950021150528963667 = (-104664158179503048444 : Int) * 1241950021150528963667 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P00AtanReduced - ((q11EdgeS005G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P00AtanReduced * ((q11EdgeS005G031082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P00AtanDown_exact : rdn q11EdgeS005G031082P00AtanRatio = q11EdgeS005G031082P00AtanDown := by
  have hBridge1 : q11EdgeS005G031082P00AtanRatio = N3.frac (-104664158179503048444) (1241950021150528963667) := by simp only [q11EdgeS005G031082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1241950021150528963667 : Nat) := by decide +kernel
  have hInt3 : (-92660297895 : Int) * 1241950021150528963667 ≤ (-104664158179503048444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-104664158179503048444 : Int) * 1099511627776 < ((-92660297895 : Int)+1) * 1241950021150528963667 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P00AtanRatio) = N3.frac (-92660297895) 1099511627776 := root129_rdn_cert (-92660297895 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-92660297895 : Int) * 1099511627776 = (-92660297895 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P00AtanRatio) = q11EdgeS005G031082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P00AtanUp_exact : rup q11EdgeS005G031082P00AtanRatio = q11EdgeS005G031082P00AtanUp := by
  have hBridge1 : q11EdgeS005G031082P00AtanRatio = N3.frac (-104664158179503048444) (1241950021150528963667) := by simp only [q11EdgeS005G031082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1241950021150528963667 : Nat) := by decide +kernel
  have hInt3 : ((-92660297894 : Int)-1) * 1241950021150528963667 < (-104664158179503048444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-104664158179503048444 : Int) * 1099511627776 ≤ (-92660297894 : Int) * 1241950021150528963667 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P00AtanRatio) = N3.frac (-92660297894) 1099511627776 := root129_rup_cert (-92660297894 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P00AtanUp = N3.frac (-46330148947) (549755813888) := by simp only [q11EdgeS005G031082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-92660297894 : Int) * 549755813888 = (-46330148947 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P00AtanRatio) = q11EdgeS005G031082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P00AtanH0 : Rat := ((18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907 : Rat) / (7 * 2 ^ 400))
def q11EdgeS005G031082P00AtanH1 : Rat := ((14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727 : Rat) / (21 * 2 ^ 320))
def q11EdgeS005G031082P00AtanH2 : Rat := ((12305532257069866575442060314373062271726113789290030525336246774453320807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS005G031082P00AtanH3 : Rat := ((1453475407355743313424662251266139529324886546901 : Rat) / (7 * 2 ^ 160))
def q11EdgeS005G031082P00AtanH4 : Rat := ((1201900967137000877171701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G031082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P00AtanP1 : Rat := ((8585930805990141431025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G031082P00AtanP2 : Rat := ((73718207805250519653869040503682234832550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G031082P00AtanP3 : Rat := ((632939431357483329207301206335064795422300042688474902088258140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G031082P00AtanP4 : Rat := ((5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G031082P00AtanP5 : Rat := ((46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G031082P00AtanP6 : Rat := ((400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G031082P00AtanH6_exact : hsum (-q11EdgeS005G031082P00AtanDown ^ 2) 6 0 = q11EdgeS005G031082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge8 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (-8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P00AtanH5_exact : hsum (-q11EdgeS005G031082P00AtanDown ^ 2) 5 1 = q11EdgeS005G031082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge8 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (-8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8585930805990141431025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH6)) = q11EdgeS005G031082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P00AtanDown ^ 2) 5 0 q11EdgeS005G031082P00AtanH6 q11EdgeS005G031082P00AtanH5 q11EdgeS005G031082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_792384b08c017346 : q11EdgeS005G031082P00AtanH4 = N3.frac (1201900967137000877171701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanH4_exact : hsum (-q11EdgeS005G031082P00AtanDown ^ 2) 4 2 = q11EdgeS005G031082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge8 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (-8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P00AtanH4 = N3.frac (1201900967137000877171701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_792384b08c017346
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8585930805990141431025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-780539164180921948275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH5) = N3.frac (-780539164180921948275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-780539164180921948275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1201900967137000877171701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH5)) = N3.frac (1201900967137000877171701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1201900967137000877171701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1201900967137000877171701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH5)) = q11EdgeS005G031082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P00AtanDown ^ 2) 4 1 q11EdgeS005G031082P00AtanH5 q11EdgeS005G031082P00AtanH4 q11EdgeS005G031082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0975c72fcf60b6d0 : q11EdgeS005G031082P00AtanH3 = N3.frac (1453475407355743313424662251266139529324886546901) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanH3_exact : hsum (-q11EdgeS005G031082P00AtanDown ^ 2) 3 3 = q11EdgeS005G031082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge8 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (-8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P00AtanH3 = N3.frac (1453475407355743313424662251266139529324886546901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0975c72fcf60b6d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P00AtanH4 = N3.frac (1201900967137000877171701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_792384b08c017346
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8585930805990141431025 : Int) * (1201900967137000877171701 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1146604282165657825574654492877641475863713725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH4) = N3.frac (-1146604282165657825574654492877641475863713725) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1146604282165657825574654492877641475863713725 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1453475407355743313424662251266139529324886546901 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH4)) = N3.frac (1453475407355743313424662251266139529324886546901) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1453475407355743313424662251266139529324886546901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1453475407355743313424662251266139529324886546901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH4)) = q11EdgeS005G031082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P00AtanDown ^ 2) 3 2 q11EdgeS005G031082P00AtanH4 q11EdgeS005G031082P00AtanH3 q11EdgeS005G031082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_95342b3789d33416 : q11EdgeS005G031082P00AtanH2 = N3.frac (12305532257069866575442060314373062271726113789290030525336246774453320807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanH2_exact : hsum (-q11EdgeS005G031082P00AtanDown ^ 2) 2 4 = q11EdgeS005G031082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge8 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (-8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P00AtanH2 = N3.frac (12305532257069866575442060314373062271726113789290030525336246774453320807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95342b3789d33416
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P00AtanH3 = N3.frac (1453475407355743313424662251266139529324886546901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0975c72fcf60b6d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8585930805990141431025 : Int) * (1453475407355743313424662251266139529324886546901 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-12479439275764746328204438165473467813254697767860436302999326919003525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH3) = N3.frac (-12479439275764746328204438165473467813254697767860436302999326919003525) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-12479439275764746328204438165473467813254697767860436302999326919003525 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12305532257069866575442060314373062271726113789290030525336246774453320807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH3)) = N3.frac (12305532257069866575442060314373062271726113789290030525336246774453320807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12305532257069866575442060314373062271726113789290030525336246774453320807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12305532257069866575442060314373062271726113789290030525336246774453320807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH3)) = q11EdgeS005G031082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P00AtanDown ^ 2) 2 3 q11EdgeS005G031082P00AtanH3 q11EdgeS005G031082P00AtanH2 q11EdgeS005G031082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d4e05af0cf2a7579 : q11EdgeS005G031082P00AtanH1 = N3.frac (14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanH1_exact : hsum (-q11EdgeS005G031082P00AtanDown ^ 2) 1 5 = q11EdgeS005G031082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge8 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (-8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P00AtanH1 = N3.frac (14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4e05af0cf2a7579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P00AtanH2 = N3.frac (12305532257069866575442060314373062271726113789290030525336246774453320807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95342b3789d33416
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8585930805990141431025 : Int) * (12305532257069866575442060314373062271726113789290030525336246774453320807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-21130889698016312757173459602051535468528845231967776774212886061396603610385702222181277567435 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH2) = N3.frac (-21130889698016312757173459602051535468528845231967776774212886061396603610385702222181277567435) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-21130889698016312757173459602051535468528845231967776774212886061396603610385702222181277567435 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH2)) = N3.frac (14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH2)) = q11EdgeS005G031082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P00AtanDown ^ 2) 1 4 q11EdgeS005G031082P00AtanH2 q11EdgeS005G031082P00AtanH1 q11EdgeS005G031082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_745cde4c6234b710 : q11EdgeS005G031082P00AtanH0 = N3.frac (18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanH0_exact : hsum (-q11EdgeS005G031082P00AtanDown ^ 2) 0 6 = q11EdgeS005G031082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge8 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (-8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P00AtanH0 = N3.frac (18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_745cde4c6234b710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P00AtanH1 = N3.frac (14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4e05af0cf2a7579
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8585930805990141431025 : Int) * (14888516582352321638493631564380710195813345120800666059306652596571348269633326743494190775853727 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-42610591059971284944633438350935279166838802571322439494940239485356737669966637641935168538261368662312799755953226725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH1) = N3.frac (-42610591059971284944633438350935279166838802571322439494940239485356737669966637641935168538261368662312799755953226725) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-42610591059971284944633438350935279166838802571322439494940239485356737669966637641935168538261368662312799755953226725 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH1)) = N3.frac (18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P00AtanDown ^ 2)) * q11EdgeS005G031082P00AtanH1)) = q11EdgeS005G031082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P00AtanDown ^ 2) 0 5 q11EdgeS005G031082P00AtanH1 q11EdgeS005G031082P00AtanH0 q11EdgeS005G031082P00AtanH1_exact hBridge33
theorem q11EdgeS005G031082P00AtanP0_exact : (q11EdgeS005G031082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9cf25c281c8f8f0 : q11EdgeS005G031082P00AtanP1 = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanP1_exact : (q11EdgeS005G031082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P00AtanP1 = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9cf25c281c8f8f0
  have hBridge2 : q11EdgeS005G031082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge10 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8585930805990141431025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P00AtanP0 * (q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8585930805990141431025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8585930805990141431025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P00AtanP0 * (q11EdgeS005G031082P00AtanDown ^ 2)) = q11EdgeS005G031082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00AtanDown ^ 2) 0 q11EdgeS005G031082P00AtanP0 q11EdgeS005G031082P00AtanP1 q11EdgeS005G031082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21de800ebbc5199c : q11EdgeS005G031082P00AtanP2 = N3.frac (73718207805250519653869040503682234832550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanP2_exact : (q11EdgeS005G031082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P00AtanP2 = N3.frac (73718207805250519653869040503682234832550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21de800ebbc5199c
  have hBridge2 : q11EdgeS005G031082P00AtanP1 = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9cf25c281c8f8f0
  have hBridge3 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge10 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8585930805990141431025 : Int) * (8585930805990141431025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (73718207805250519653869040503682234832550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P00AtanP1 * (q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (73718207805250519653869040503682234832550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73718207805250519653869040503682234832550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (73718207805250519653869040503682234832550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P00AtanP1 * (q11EdgeS005G031082P00AtanDown ^ 2)) = q11EdgeS005G031082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00AtanDown ^ 2) 1 q11EdgeS005G031082P00AtanP1 q11EdgeS005G031082P00AtanP2 q11EdgeS005G031082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_55ab69b53eea3556 : q11EdgeS005G031082P00AtanP3 = N3.frac (632939431357483329207301206335064795422300042688474902088258140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanP3_exact : (q11EdgeS005G031082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P00AtanP3 = N3.frac (632939431357483329207301206335064795422300042688474902088258140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55ab69b53eea3556
  have hBridge2 : q11EdgeS005G031082P00AtanP2 = N3.frac (73718207805250519653869040503682234832550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21de800ebbc5199c
  have hBridge3 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge10 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73718207805250519653869040503682234832550625 : Int) * (8585930805990141431025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (632939431357483329207301206335064795422300042688474902088258140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P00AtanP2 * (q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (632939431357483329207301206335064795422300042688474902088258140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (632939431357483329207301206335064795422300042688474902088258140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (632939431357483329207301206335064795422300042688474902088258140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P00AtanP2 * (q11EdgeS005G031082P00AtanDown ^ 2)) = q11EdgeS005G031082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00AtanDown ^ 2) 2 q11EdgeS005G031082P00AtanP2 q11EdgeS005G031082P00AtanP3 q11EdgeS005G031082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5af35ad1a2a12ea8 : q11EdgeS005G031082P00AtanP4 = N3.frac (5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanP4_exact : (q11EdgeS005G031082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P00AtanP4 = N3.frac (5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5af35ad1a2a12ea8
  have hBridge2 : q11EdgeS005G031082P00AtanP3 = N3.frac (632939431357483329207301206335064795422300042688474902088258140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55ab69b53eea3556
  have hBridge3 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge10 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (632939431357483329207301206335064795422300042688474902088258140625 : Int) * (8585930805990141431025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P00AtanP3 * (q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P00AtanP3 * (q11EdgeS005G031082P00AtanDown ^ 2)) = q11EdgeS005G031082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00AtanDown ^ 2) 3 q11EdgeS005G031082P00AtanP3 q11EdgeS005G031082P00AtanP4 q11EdgeS005G031082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a371d821e97ea105 : q11EdgeS005G031082P00AtanP5 = N3.frac (46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanP5_exact : (q11EdgeS005G031082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P00AtanP5 = N3.frac (46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a371d821e97ea105
  have hBridge2 : q11EdgeS005G031082P00AtanP4 = N3.frac (5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5af35ad1a2a12ea8
  have hBridge3 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge10 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5434374162018098637831371960309792374006158772647326713773419526212674129333043187890625 : Int) * (8585930805990141431025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P00AtanP4 * (q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P00AtanP4 * (q11EdgeS005G031082P00AtanDown ^ 2)) = q11EdgeS005G031082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00AtanDown ^ 2) 4 q11EdgeS005G031082P00AtanP4 q11EdgeS005G031082P00AtanP5 q11EdgeS005G031082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_429cac4c4d80756c : q11EdgeS005G031082P00AtanP6 = N3.frac (400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanP6_exact : (q11EdgeS005G031082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P00AtanP6 = N3.frac (400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_429cac4c4d80756c
  have hBridge2 : q11EdgeS005G031082P00AtanP5 = N3.frac (46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a371d821e97ea105
  have hBridge3 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92660297895 : Int) * (-92660297895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8585930805990141431025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P00AtanDown ^ 2) = (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanDown) := pow_two q11EdgeS005G031082P00AtanDown
  have hBridge10 : (q11EdgeS005G031082P00AtanDown ^ 2) = N3.frac (8585930805990141431025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46659160528948053071590800296649041522553757189312763891999002200314227975759024272215335469079276388681640625 : Int) * (8585930805990141431025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P00AtanP5 * (q11EdgeS005G031082P00AtanDown ^ 2)) = N3.frac (400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P00AtanP5 * (q11EdgeS005G031082P00AtanDown ^ 2)) = q11EdgeS005G031082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P00AtanDown ^ 2) 5 q11EdgeS005G031082P00AtanP5 q11EdgeS005G031082P00AtanP6 q11EdgeS005G031082P00AtanP5_exact hBridge19
def q11EdgeS005G031082P00AtanSeries : QI := ⟨((-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945 : Rat) / (91 * 2 ^ 520)), ((-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS005G031082P00AtanShifted : QI := ⟨((83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Rat) / (43392181396484375 * 2 ^ 520)), ((83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS005G031082P00AtanPositive : QI := ⟨((83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Rat) / (43392181396484375 * 2 ^ 520)), ((83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS005G031082P00AtanValue : QI := ⟨((-615095085049 : Rat) / 1099511627776), ((-615095085047 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e097f11e338102ac : q11EdgeS005G031082P00AtanSeries.lo = N3.frac (-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5066afd87641ab30 : q11EdgeS005G031082P00AtanSeries.hi = N3.frac (-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanSeries_exact : atser q11EdgeS005G031082P00AtanRatio = q11EdgeS005G031082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P00AtanRatio q11EdgeS005G031082P00AtanDown q11EdgeS005G031082P00AtanUp q11EdgeS005G031082P00AtanH0 q11EdgeS005G031082P00AtanP6 q11EdgeS005G031082P00AtanSeries
    q11EdgeS005G031082P00AtanDown_exact q11EdgeS005G031082P00AtanUp_exact q11EdgeS005G031082P00AtanH0_exact q11EdgeS005G031082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P00AtanDown = N3.frac (-92660297895) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P00AtanUp = N3.frac (-46330148947) (549755813888) := by simp only [q11EdgeS005G031082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P00AtanH0 = N3.frac (18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_745cde4c6234b710
  have hBridge7 : q11EdgeS005G031082P00AtanP6 = N3.frac (400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_429cac4c4d80756c
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-92660297895 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (-92660297895 : Int) * (18033138555548388842646800765670147841141101747233242150319675256299176616447921724765582304422703451389009404053279226907 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (-1670955990538923715246946839215709988268825624627137209695291478728342180523282583770421055370948277806950262908533273616817919460765 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanH0) = N3.frac (-1670955990538923715246946839215709988268825624627137209695291478728342180523282583770421055370948277806950262908533273616817919460765) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G031082P00AtanDown) = N3.frac (92660297895) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-92660297895) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (92660297895 : Int) * (400612323767134351088704143827794705661167482605546698235922447897262551243353453148142483700825885540995445942787686886582275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (37120857260670857582366843536604383007467621871717187837874245012277964353236833607483808105623708611755811255897076193648698716122239990234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G031082P00AtanDown) * q11EdgeS005G031082P00AtanP6) = N3.frac (37120857260670857582366843536604383007467621871717187837874245012277964353236833607483808105623708611755811255897076193648698716122239990234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (37120857260670857582366843536604383007467621871717187837874245012277964353236833607483808105623708611755811255897076193648698716122239990234375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (37120857260670857582366843536604383007467621871717187837874245012277964353236833607483808105623708611755811255897076193648698716122239990234375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G031082P00AtanDown) * q11EdgeS005G031082P00AtanP6) / (13 : Rat)) = N3.frac (37120857260670857582366843536604383007467621871717187837874245012277964353236833607483808105623708611755811255897076193648698716122239990234375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt33 : ((-1670955990538923715246946839215709988268825624627137209695291478728342180523282583770421055370948277806950262908533273616817919460765 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (37120857260670857582366843536604383007467621871717187837874245012277964353236833607483808105623708611755811255897076193648698716122239990234375 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanH0) - (((-q11EdgeS005G031082P00AtanDown) * q11EdgeS005G031082P00AtanP6) / (13 : Rat))) = N3.frac (-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt38 : ((-1670955990538923715246946839215709988268825624627137209695291478728342180523282583770421055370948277806950262908533273616817919460765 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (37120857260670857582366843536604383007467621871717187837874245012277964353236833607483808105623708611755811255897076193648698716122239990234375 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-26260803925228897922492502938863741889656836502347822801552601738627978331502214095368776101333852465580245766443209391497745942286525600889523014186125759695 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanH0) + (((-q11EdgeS005G031082P00AtanDown) * q11EdgeS005G031082P00AtanP6) / (13 : Rat))) = N3.frac (-26260803925228897922492502938863741889656836502347822801552601738627978331502214095368776101333852465580245766443209391497745942286525600889523014186125759695) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-46330148947 : Int) * 1099511627776 - (-92660297895 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G031082P00AtanUp - q11EdgeS005G031082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt48 : ((-26260803925228897922492502938863741889656836502347822801552601738627978331502214095368776101333852465580245766443209391497745942286525600889523014186125759695 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanH0) + (((-q11EdgeS005G031082P00AtanDown) * q11EdgeS005G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P00AtanUp - q11EdgeS005G031082P00AtanDown)) = N3.frac (-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G031082P00AtanSeries.lo = N3.frac (-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e097f11e338102ac
  have hBridge53 : q11EdgeS005G031082P00AtanSeries.hi = N3.frac (-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5066afd87641ab30
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt56 : (-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanH0) - (((-q11EdgeS005G031082P00AtanDown) * q11EdgeS005G031082P00AtanP6) / (13 : Rat))) = q11EdgeS005G031082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt60 : (-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G031082P00AtanDown * q11EdgeS005G031082P00AtanH0) + (((-q11EdgeS005G031082P00AtanDown) * q11EdgeS005G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P00AtanUp - q11EdgeS005G031082P00AtanDown)) = q11EdgeS005G031082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b3b8e32cc36d6c49 : q11EdgeS005G031082P00AtanShifted.lo = N3.frac (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66a27e0723c55112 : q11EdgeS005G031082P00AtanShifted.hi = N3.frac (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanShifted_exact : atanS q11EdgeS005G031082P00AtanReduced = q11EdgeS005G031082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P00AtanReduced q11EdgeS005G031082P00AtanRatio q11EdgeS005G031082P00AtanIndex q11EdgeS005G031082P00AtanSeries q11EdgeS005G031082P00AtanShifted
    q11EdgeS005G031082P00AtanIndex_exact q11EdgeS005G031082P00AtanRatio_exact q11EdgeS005G031082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P00AtanSeries.lo = N3.frac (-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e097f11e338102ac
  have hBridge9 : q11EdgeS005G031082P00AtanSeries.hi = N3.frac (-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5066afd87641ab30
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((643501108793284386802 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (-26260803925229417614494152330869895025466348963709927348258805779257708570932385986869721417004357238893724498363773972855328501353236682671548725545989040945 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G031082P00AtanSeries.lo) = N3.frac (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((643501108793284386803 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (-26260803924944818804413747645808016541745658368524700370570089363899795048176305267136177429902904610201467997067665140765697939603039835102707780223253353679 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G031082P00AtanSeries.hi) = N3.frac (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P00AtanShifted.lo = N3.frac (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3b8e32cc36d6c49
  have hBridge21 : q11EdgeS005G031082P00AtanShifted.hi = N3.frac (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66a27e0723c55112
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G031082P00AtanSeries.lo) = q11EdgeS005G031082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G031082P00AtanSeries.hi) = q11EdgeS005G031082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_86511764239b8e94 : q11EdgeS005G031082P00AtanPositive.lo = N3.frac (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c6dfee88643907b : q11EdgeS005G031082P00AtanPositive.hi = N3.frac (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P00AtanPositive_exact : atanP q11EdgeS005G031082P00AtanMagnitude = q11EdgeS005G031082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P00AtanMagnitude q11EdgeS005G031082P00AtanReduced q11EdgeS005G031082P00AtanShifted q11EdgeS005G031082P00AtanPositive
    q11EdgeS005G031082P00AtanReduced_exact q11EdgeS005G031082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P00AtanMagnitude = N3.frac (132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (132287737229342987889 : Int) * 1 ≤ (1 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P00AtanShifted.lo = N3.frac (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3b8e32cc36d6c49
  have hBridge10 : q11EdgeS005G031082P00AtanShifted.hi = N3.frac (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66a27e0723c55112
  have hBridge11 : q11EdgeS005G031082P00AtanPositive.lo = N3.frac (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86511764239b8e94
  have hBridge12 : q11EdgeS005G031082P00AtanPositive.hi = N3.frac (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c6dfee88643907b
  have hInt13 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt15 : (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G031082P00AtanShifted.lo = q11EdgeS005G031082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt19 : (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G031082P00AtanShifted.hi = q11EdgeS005G031082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G031082P00AtanValue_exact : atanI q11EdgeS005G031082P00AtanArgument = q11EdgeS005G031082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P00AtanArgument q11EdgeS005G031082P00AtanMagnitude q11EdgeS005G031082P00AtanPositive q11EdgeS005G031082P00AtanValue
    q11EdgeS005G031082P00AtanMagnitude_exact q11EdgeS005G031082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P00AtanArgument = N3.frac (-132287737229342987889) (211271702365625000000) := by simp only [q11EdgeS005G031082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-132287737229342987889 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P00AtanPositive.lo = N3.frac (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86511764239b8e94
  have hBridge10 : q11EdgeS005G031082P00AtanPositive.hi = N3.frac (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c6dfee88643907b
  have hBridge11 : (-q11EdgeS005G031082P00AtanPositive.hi) = N3.frac (-83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : (-615095085049 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (-83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 90336100623724206333143094202735106045301066122744638495937453323100534180082671854752377832556347632195501778509904619409891809224664678683892931938040761034898035154354176 rfl
  have hInt14 : (-83320459983408259403301252926044295590920010809285392557605595239670116152295533809381202948123493262425059672824816779434349086595864058470236149070853124613000319403877349 : Int) * 1099511627776 < ((-615095085049 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58603172035550248752457037002920655380556146972214809425552303925273553556330020392436411368272291518169842349294078611509493363613120705242555073378567238965101964845645823 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P00AtanPositive.hi)) = N3.frac (-615095085049) 1099511627776 := root129_rdn_cert (-615095085049 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P00AtanPositive.lo) = N3.frac (-83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((-615095085047 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (-83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90608569067645424890637457804336377067685874369103917655807226538333997674401177453452142903146566007546092209571270494437872037044141720543885440617950713618389999481257983 rfl
  have hInt19 : (-83320459983272552115325582598572647743862493241868519403406721852564921145503690010206662332113759118660643471735813686505892997614946496648522703513867844309296954894654491 : Int) * 1099511627776 ≤ (-615095085047 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58330703591629030194962673401319384358171338725855530265682530710040090062011514793736646297682073142819251918232712736481513135793643663382562564698657286381610000518742016 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P00AtanPositive.lo)) = N3.frac (-615095085047) 1099511627776 := root129_rup_cert (-615095085047 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P00AtanValue.lo = N3.frac (-615095085049) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P00AtanValue.hi = N3.frac (-615095085047) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-615095085049 : Int) * 1099511627776 = (-615095085049 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P00AtanPositive.hi)) = q11EdgeS005G031082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-615095085047 : Int) * 1099511627776 = (-615095085047 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P00AtanPositive.lo)) = q11EdgeS005G031082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P00 : EV := ⟨⟨((226498880839 : Rat) / 1099511627776), ((226498880841 : Rat) / 1099511627776)⟩, ⟨((-1324854982447 : Rat) / 2199023255552), ((-1324854982445 : Rat) / 2199023255552)⟩, ⟨((-615095085049 : Rat) / 1099511627776), ((-615095085047 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G031082P00AtU_exact : edge q11EdgeS005G031082P00U q11EdgeS005G031082Y = q11EdgeS005G031082P00 := by
  refine q11Edge082_exact q11EdgeS005G031082P00U q11EdgeS005G031082Y q11EdgeS005G031082P00LogArgument q11EdgeS005G031082P00AtanArgument q11EdgeS005G031082P00LogValue q11EdgeS005G031082P00AtanValue q11EdgeS005G031082P00
    q11EdgeS005G031082P00LogArgument_exact q11EdgeS005G031082P00AtanArgument_exact q11EdgeS005G031082P00LogValue_exact q11EdgeS005G031082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P00U = N3.frac (-132287737229342987889) (455325664616049445000) := by simp only [q11EdgeS005G031082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (455325664616049445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-132287737229342987889 : Int) * 1 < (0 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P00LogValue.lo = N3.frac (-1324854982447) (1099511627776) := by simp only [q11EdgeS005G031082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P00LogValue.hi = N3.frac (-1324854982445) (1099511627776) := by simp only [q11EdgeS005G031082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1324854982447 : Int) * (2199023255552 : Int) = (-1324854982447 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.lo) = N3.frac (-1324854982447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1324854982445 : Int) * (2199023255552 : Int) = (-1324854982445 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.hi) = N3.frac (-1324854982445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P00AtanValue.lo = N3.frac (-615095085049) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P00AtanValue.hi = N3.frac (-615095085047) (1099511627776) := by simp only [q11EdgeS005G031082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1324854982445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3523878237997 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3523878237997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-132287737229342987889 : Int) * (-3523878237997 : Int) * (1001271725340363142652902768640000 : Int) = (466165878376347306848256630618333 : Int) * 455325664616049445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.hi) - (1 : Rat))) = N3.frac (466165878376347306848256630618333) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-615095085049 : Int) * (12515896566754539283161284608 : Int) = (-3248804643375778096726015625 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P00AtanValue.lo) = N3.frac (-3248804643375778096726015625) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((466165878376347306848256630618333 : Int) * 12515896566754539283161284608 + (-3248804643375778096726015625 : Int) * 1001271725340363142652902768640000) * (1001271725340363142652902768640000 : Int) = (206261506906285059110175380618333 : Int) * 1001271725340363142652902768640000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P00AtanValue.lo)) = N3.frac (206261506906285059110175380618333) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1324854982447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3523878237999 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.lo) - (1 : Rat)) = N3.frac (-3523878237999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-132287737229342987889 : Int) * (-3523878237999 : Int) * (1001271725340363142652902768640000 : Int) = (466165878376611882322715316594111 : Int) * 455325664616049445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.lo) - (1 : Rat))) = N3.frac (466165878376611882322715316594111) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-615095085047 : Int) * (12515896566754539283161284608 : Int) = (-3248804643365214511607734375 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P00AtanValue.hi) = N3.frac (-3248804643365214511607734375) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((466165878376611882322715316594111 : Int) * 12515896566754539283161284608 + (-3248804643365214511607734375 : Int) * 1001271725340363142652902768640000) * (1001271725340363142652902768640000 : Int) = (206261506907394721394096566594111 : Int) * 1001271725340363142652902768640000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P00AtanValue.hi)) = N3.frac (206261506907394721394096566594111) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1001271725340363142652902768640000 : Nat) := by decide +kernel
  have hInt79 : (226498880839 : Int) * 1001271725340363142652902768640000 ≤ (206261506906285059110175380618333 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (206261506906285059110175380618333 : Int) * 1099511627776 < ((226498880839 : Int)+1) * 1001271725340363142652902768640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P00AtanValue.lo))) = N3.frac (226498880839) 1099511627776 := root129_rdn_cert (226498880839 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1001271725340363142652902768640000 : Nat) := by decide +kernel
  have hInt83 : ((226498880841 : Int)-1) * 1001271725340363142652902768640000 < (206261506907394721394096566594111 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (206261506907394721394096566594111 : Int) * 1099511627776 ≤ (226498880841 : Int) * 1001271725340363142652902768640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P00AtanValue.hi))) = N3.frac (226498880841) 1099511627776 := root129_rup_cert (226498880841 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P00.g.lo = N3.frac (226498880839) (1099511627776) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (226498880839 : Int) * 1099511627776 = (226498880839 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P00AtanValue.lo))) = q11EdgeS005G031082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P00.g.hi = N3.frac (226498880841) (1099511627776) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (226498880841 : Int) * 1099511627776 = (226498880841 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P00AtanValue.hi))) = q11EdgeS005G031082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P00.l.lo = N3.frac (-1324854982447) (2199023255552) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1324854982447 : Int) * 2199023255552 = (-1324854982447 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.lo) = q11EdgeS005G031082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P00.l.hi = N3.frac (-1324854982445) (2199023255552) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1324854982445 : Int) * 2199023255552 = (-1324854982445 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P00LogValue.hi) = q11EdgeS005G031082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P00.a.lo = N3.frac (-615095085049) (1099511627776) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-615095085049 : Int) * 1099511627776 = (-615095085049 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P00AtanValue.lo = q11EdgeS005G031082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P00.a.hi = N3.frac (-615095085047) (1099511627776) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-615095085047 : Int) * 1099511627776 = (-615095085047 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P00AtanValue.hi = q11EdgeS005G031082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P00_exact : edge (q11EdgeS005G031082X - pinnedEdge 0) q11EdgeS005G031082Y = q11EdgeS005G031082P00 := by
  rw [q11EdgeS005G031082P00U_exact]
  exact q11EdgeS005G031082P00AtU_exact

end Li2Lean.P0.Q11Data
end
