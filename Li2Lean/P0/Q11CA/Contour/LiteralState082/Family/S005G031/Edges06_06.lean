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

def q11EdgeS005G031082P06U : Rat := ((-473781985691380071639 : Rat) / 455325664616049445000)
def q11EdgeS005G031082P06LogArgument : Rat := ((269105102186136307160323290914548772146321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082P06AtanArgument : Rat := ((-473781985691380071639 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082P06U_exact : q11EdgeS005G031082X - pinnedEdge 6 = q11EdgeS005G031082P06U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (32 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (-473781985691380071639 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 6) = N3.frac (-473781985691380071639) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P06U = N3.frac (-473781985691380071639) (455325664616049445000) := by simp only [q11EdgeS005G031082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-473781985691380071639 : Int) * 455325664616049445000 = (-473781985691380071639 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 6) = q11EdgeS005G031082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P06LogArgument_exact : q11EdgeS005G031082P06U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P06LogArgument := by
  have hBridge1 : q11EdgeS005G031082P06U = N3.frac (-473781985691380071639) (455325664616049445000) := by simp only [q11EdgeS005G031082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-473781985691380071639 : Int) * (-473781985691380071639 : Int) * (207321460858047141582429878684808025000000 : Int) = (224469369965667070939141650289548772146321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P06U * q11EdgeS005G031082P06U) = N3.frac (224469369965667070939141650289548772146321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06U ^ 2) = (q11EdgeS005G031082P06U * q11EdgeS005G031082P06U) := pow_two q11EdgeS005G031082P06U
  have hBridge8 : (q11EdgeS005G031082P06U ^ 2) = N3.frac (224469369965667070939141650289548772146321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((224469369965667070939141650289548772146321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (269105102186136307160323290914548772146321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P06U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P06LogArgument = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (269105102186136307160323290914548772146321 : Int) * 207321460858047141582429878684808025000000 = (269105102186136307160323290914548772146321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P06U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P06AtanArgument_exact : q11EdgeS005G031082P06U / q11EdgeS005G031082Y = q11EdgeS005G031082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P06U = N3.frac (-473781985691380071639) (455325664616049445000) := by simp only [q11EdgeS005G031082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-473781985691380071639 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (-473781985691380071639 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P06U / q11EdgeS005G031082Y) = N3.frac (-473781985691380071639) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P06AtanArgument = N3.frac (-473781985691380071639) (211271702365625000000) := by simp only [q11EdgeS005G031082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-473781985691380071639 : Int) * 211271702365625000000 = (-473781985691380071639 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P06U / q11EdgeS005G031082Y) = q11EdgeS005G031082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P06LogK : Int := 0
def q11EdgeS005G031082P06LogDown : Rat := ((1427175882915 : Rat) / 1099511627776)
def q11EdgeS005G031082P06LogUp : Rat := ((356793970729 : Rat) / 274877906944)
def q11EdgeS005G031082P06LogY : Rat := ((327664255139 : Rat) / 2526687510691)
theorem q11EdgeS005G031082P06LogK_exact : logRed q11EdgeS005G031082P06LogArgument = q11EdgeS005G031082P06LogK := by
  have hBridge1 : q11EdgeS005G031082P06LogArgument = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (41784272658959905140358000947587946988081 : Int) * 269105102186136307160323290914548772146321 + (-54236357958917686477484924830791806897991 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P06LogArgument.num = (269105102186136307160323290914548772146321 : Int) ∧ q11EdgeS005G031082P06LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (41784272658959905140358000947587946988081) (-54236357958917686477484924830791806897991) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 269105102186136307160323290914548772146321 := by decide +kernel
  have hInt6 : (269105102186136307160323290914548772146321 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 269105102186136307160323290914548772146321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (269105102186136307160323290914548772146321 : Int) * 1 * (207321460858047141582429878684808025000000 : Int) = (269105102186136307160323290914548772146321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P06LogArgument / pow2z (0 : Int)) = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (269105102186136307160323290914548772146321 : Int) * 3 ≤ (4 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G031082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 207321460858047141582429878684808025000000 ≤ (269105102186136307160323290914548772146321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 137 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 269105102186136307160323290914548772146321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G031082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G031082P06LogDown_exact : rdn (q11EdgeS005G031082P06LogArgument / pow2z q11EdgeS005G031082P06LogK) = q11EdgeS005G031082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogArgument = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (269105102186136307160323290914548772146321 : Int) * 1 * (207321460858047141582429878684808025000000 : Int) = (269105102186136307160323290914548772146321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P06LogArgument / pow2z q11EdgeS005G031082P06LogK) = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207321460858047141582429878684808025000000 : Nat) := by decide +kernel
  have hInt17 : (1427175882915 : Int) * 207321460858047141582429878684808025000000 ≤ (269105102186136307160323290914548772146321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (269105102186136307160323290914548772146321 : Int) * 1099511627776 < ((1427175882915 : Int)+1) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082P06LogArgument / pow2z q11EdgeS005G031082P06LogK)) = N3.frac (1427175882915) 1099511627776 := root129_rdn_cert (1427175882915 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P06LogDown = N3.frac (1427175882915) (1099511627776) := by simp only [q11EdgeS005G031082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1427175882915 : Int) * 1099511627776 = (1427175882915 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082P06LogArgument / pow2z q11EdgeS005G031082P06LogK)) = q11EdgeS005G031082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P06LogUp_exact : rup (q11EdgeS005G031082P06LogArgument / pow2z q11EdgeS005G031082P06LogK) = q11EdgeS005G031082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogArgument = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (269105102186136307160323290914548772146321 : Int) * 1 * (207321460858047141582429878684808025000000 : Int) = (269105102186136307160323290914548772146321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P06LogArgument / pow2z q11EdgeS005G031082P06LogK) = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207321460858047141582429878684808025000000 : Nat) := by decide +kernel
  have hInt17 : ((1427175882916 : Int)-1) * 207321460858047141582429878684808025000000 < (269105102186136307160323290914548772146321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (269105102186136307160323290914548772146321 : Int) * 1099511627776 ≤ (1427175882916 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082P06LogArgument / pow2z q11EdgeS005G031082P06LogK)) = N3.frac (1427175882916) 1099511627776 := root129_rup_cert (1427175882916 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P06LogUp = N3.frac (356793970729) (274877906944) := by simp only [q11EdgeS005G031082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1427175882916 : Int) * 274877906944 = (356793970729 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082P06LogArgument / pow2z q11EdgeS005G031082P06LogK)) = q11EdgeS005G031082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P06LogY_exact : logCoordinate q11EdgeS005G031082P06LogDown = q11EdgeS005G031082P06LogY := by
  have hBridge1 : q11EdgeS005G031082P06LogDown = N3.frac (1427175882915) (1099511627776) := by simp only [q11EdgeS005G031082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1427175882915 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (327664255139 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P06LogDown - (1 : Rat)) = N3.frac (327664255139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1427175882915 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2526687510691 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P06LogDown + (1 : Rat)) = N3.frac (2526687510691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (327664255139 : Int) * 1099511627776 * (2526687510691 : Int) = (327664255139 : Int) * 1099511627776 * (2526687510691 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P06LogDown - (1 : Rat)) / (q11EdgeS005G031082P06LogDown + (1 : Rat))) = N3.frac (327664255139) (2526687510691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P06LogDown = ((q11EdgeS005G031082P06LogDown - (1 : Rat)) / (q11EdgeS005G031082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P06LogDown = N3.frac (327664255139) (2526687510691) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (327664255139 : Int) * 2526687510691 = (327664255139 : Int) * 2526687510691 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P06LogDown = q11EdgeS005G031082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P06LogH0 : Rat := ((36954816413405909433713594503748938017741949869789787177871745024818074495887618349566763077416540514045344838760829349870012748 : Rat) / 36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465)
def q11EdgeS005G031082P06LogH1 : Rat := ((1938238779932087283457762302333396492132149875868854896926968732743926104338084383462251919727344105923 : Rat) / 5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265)
def q11EdgeS005G031082P06LogH2 : Rat := ((182514169879836024097302241117470476907879558488768522645923302530128246208608 : Rat) / 901596964599452067763868465349163138046016720094362612107806962740559046996065)
def q11EdgeS005G031082P06LogH3 : Rat := ((4088483547848678536137672251650695103971699480967199 : Rat) / 28244856281177377518833596556861416385245510171135173)
def q11EdgeS005G031082P06LogH4 : Rat := ((71191922320362865823456180 : Rat) / 632030827891506341690450619)
def q11EdgeS005G031082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P06LogP1 : Rat := ((107363864095795687909321 : Rat) / 6384149776681882239297481)
def q11EdgeS005G031082P06LogP2 : Rat := ((11526999313580486426142382174708029623918681041 : Rat) / 40757368371107326867003746835297859141768412945361)
def q11EdgeS005G031082P06LogP3 : Rat := ((1237583187735585526484910434252182889999303242072624312107829129883161 : Rat) / 260201144184546051302703741803510285150365575784808834663147752594677935641)
def q11EdgeS005G031082P06LogP4 : Rat := ((132871713175285005240035093627021362216453585558402196080969293292006755180076929941092843681 : Rat) / 1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321)
def q11EdgeS005G031082P06LogP5 : Rat := ((14265620555526844631146832741429886206085845851422363481546728062616129969590432482430172924000735886169489555850601 : Rat) / 10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401)
def q11EdgeS005G031082P06LogP6 : Rat := ((1531612146565773529897622792036823795344115133030657578508642093699417283025474825089181983668352843721957113770197537271823604573511351921 : Rat) / 67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881)
theorem q11EdgeS005G031082P06LogH6_exact : hsum (q11EdgeS005G031082P06LogY ^ 2) 6 0 = q11EdgeS005G031082P06LogH6 := by
  have hBridge1 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge8 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P06LogH5_exact : hsum (q11EdgeS005G031082P06LogY ^ 2) 5 1 = q11EdgeS005G031082P06LogH5 := by
  have hBridge1 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge8 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107363864095795687909321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6384149776681882239297481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH6)) = q11EdgeS005G031082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 5 0 q11EdgeS005G031082P06LogH6 q11EdgeS005G031082P06LogH5 q11EdgeS005G031082P06LogH6_exact hBridge32
theorem q11EdgeS005G031082P06LogH4_exact : hsum (q11EdgeS005G031082P06LogY ^ 2) 4 2 = q11EdgeS005G031082P06LogH4 := by
  have hBridge1 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge8 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogH4 = N3.frac (71191922320362865823456180) (632030827891506341690450619) := by simp only [q11EdgeS005G031082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70225647543500704632272291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107363864095795687909321 : Int) * (1 : Int) * (70225647543500704632272291 : Int) = (107363864095795687909321 : Int) * 6384149776681882239297481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH5) = N3.frac (107363864095795687909321) (70225647543500704632272291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70225647543500704632272291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (632030827891506341690450619 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70225647543500704632272291 + (107363864095795687909321 : Int) * 9) * (632030827891506341690450619 : Int) = (71191922320362865823456180 : Int) * 9 * 70225647543500704632272291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH5)) = N3.frac (71191922320362865823456180) (632030827891506341690450619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (632030827891506341690450619 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (632030827891506341690450619 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71191922320362865823456180 : Int) * 632030827891506341690450619 = (71191922320362865823456180 : Int) * 632030827891506341690450619 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH5)) = q11EdgeS005G031082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 4 1 q11EdgeS005G031082P06LogH5 q11EdgeS005G031082P06LogH4 q11EdgeS005G031082P06LogH5_exact hBridge32
theorem q11EdgeS005G031082P06LogH3_exact : hsum (q11EdgeS005G031082P06LogY ^ 2) 3 3 = q11EdgeS005G031082P06LogH3 := by
  have hBridge1 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge8 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogH3 = N3.frac (4088483547848678536137672251650695103971699480967199) (28244856281177377518833596556861416385245510171135173) := by simp only [q11EdgeS005G031082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P06LogH4 = N3.frac (71191922320362865823456180) (632030827891506341690450619) := by simp only [q11EdgeS005G031082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (632030827891506341690450619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4034979468739625359833370936694488055035072881590739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107363864095795687909321 : Int) * (71191922320362865823456180 : Int) * (4034979468739625359833370936694488055035072881590739 : Int) = (7643439872721882329185902136601006990946657053780 : Int) * 6384149776681882239297481 * 632030827891506341690450619 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH4) = N3.frac (7643439872721882329185902136601006990946657053780) (4034979468739625359833370936694488055035072881590739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4034979468739625359833370936694488055035072881590739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28244856281177377518833596556861416385245510171135173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4034979468739625359833370936694488055035072881590739 + (7643439872721882329185902136601006990946657053780 : Int) * 7) * (28244856281177377518833596556861416385245510171135173 : Int) = (4088483547848678536137672251650695103971699480967199 : Int) * 7 * 4034979468739625359833370936694488055035072881590739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH4)) = N3.frac (4088483547848678536137672251650695103971699480967199) (28244856281177377518833596556861416385245510171135173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28244856281177377518833596556861416385245510171135173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28244856281177377518833596556861416385245510171135173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4088483547848678536137672251650695103971699480967199 : Int) * 28244856281177377518833596556861416385245510171135173 = (4088483547848678536137672251650695103971699480967199 : Int) * 28244856281177377518833596556861416385245510171135173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH4)) = q11EdgeS005G031082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 3 2 q11EdgeS005G031082P06LogH4 q11EdgeS005G031082P06LogH3 q11EdgeS005G031082P06LogH4_exact hBridge32
theorem q11EdgeS005G031082P06LogH2_exact : hsum (q11EdgeS005G031082P06LogY ^ 2) 2 4 = q11EdgeS005G031082P06LogH2 := by
  have hBridge1 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge8 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogH2 = N3.frac (182514169879836024097302241117470476907879558488768522645923302530128246208608) (901596964599452067763868465349163138046016720094362612107806962740559046996065) := by simp only [q11EdgeS005G031082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P06LogH3 = N3.frac (4088483547848678536137672251650695103971699480967199) (28244856281177377518833596556861416385245510171135173) := by simp only [q11EdgeS005G031082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28244856281177377518833596556861416385245510171135173 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180319392919890413552773693069832627609203344018872522421561392548111809399213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107363864095795687909321 : Int) * (4088483547848678536137672251650695103971699480967199 : Int) * (180319392919890413552773693069832627609203344018872522421561392548111809399213 : Int) = (438955391989122108905709609527569859735242893979200044872381996403287361879 : Int) * 6384149776681882239297481 * 28244856281177377518833596556861416385245510171135173 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH3) = N3.frac (438955391989122108905709609527569859735242893979200044872381996403287361879) (180319392919890413552773693069832627609203344018872522421561392548111809399213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180319392919890413552773693069832627609203344018872522421561392548111809399213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (901596964599452067763868465349163138046016720094362612107806962740559046996065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180319392919890413552773693069832627609203344018872522421561392548111809399213 + (438955391989122108905709609527569859735242893979200044872381996403287361879 : Int) * 5) * (901596964599452067763868465349163138046016720094362612107806962740559046996065 : Int) = (182514169879836024097302241117470476907879558488768522645923302530128246208608 : Int) * 5 * 180319392919890413552773693069832627609203344018872522421561392548111809399213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH3)) = N3.frac (182514169879836024097302241117470476907879558488768522645923302530128246208608) (901596964599452067763868465349163138046016720094362612107806962740559046996065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (901596964599452067763868465349163138046016720094362612107806962740559046996065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (901596964599452067763868465349163138046016720094362612107806962740559046996065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (182514169879836024097302241117470476907879558488768522645923302530128246208608 : Int) * 901596964599452067763868465349163138046016720094362612107806962740559046996065 = (182514169879836024097302241117470476907879558488768522645923302530128246208608 : Int) * 901596964599452067763868465349163138046016720094362612107806962740559046996065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH3)) = q11EdgeS005G031082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 2 3 q11EdgeS005G031082P06LogH3 q11EdgeS005G031082P06LogH2 q11EdgeS005G031082P06LogH3_exact hBridge32
theorem q11EdgeS005G031082P06LogH1_exact : hsum (q11EdgeS005G031082P06LogY ^ 2) 1 5 = q11EdgeS005G031082P06LogH1 := by
  have hBridge1 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge8 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogH1 = N3.frac (1938238779932087283457762302333396492132149875868854896926968732743926104338084383462251919727344105923) (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265) := by simp only [q11EdgeS005G031082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P06LogH2 = N3.frac (182514169879836024097302241117470476907879558488768522645923302530128246208608) (901596964599452067763868465349163138046016720094362612107806962740559046996065) := by simp only [q11EdgeS005G031082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (901596964599452067763868465349163138046016720094362612107806962740559046996065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107363864095795687909321 : Int) * (182514169879836024097302241117470476907879558488768522645923302530128246208608 : Int) * (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 : Int) = (19595426530535681690321047427283304609423424678755518743876040022682307224595601864969495644353635168 : Int) * 6384149776681882239297481 * 901596964599452067763868465349163138046016720094362612107806962740559046996065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH2) = N3.frac (19595426530535681690321047427283304609423424678755518743876040022682307224595601864969495644353635168) (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 + (19595426530535681690321047427283304609423424678755518743876040022682307224595601864969495644353635168 : Int) * 3) * (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 : Int) = (1938238779932087283457762302333396492132149875868854896926968732743926104338084383462251919727344105923 : Int) * 3 * 5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH2)) = N3.frac (1938238779932087283457762302333396492132149875868854896926968732743926104338084383462251919727344105923) (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1938238779932087283457762302333396492132149875868854896926968732743926104338084383462251919727344105923 : Int) * 5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 = (1938238779932087283457762302333396492132149875868854896926968732743926104338084383462251919727344105923 : Int) * 5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH2)) = q11EdgeS005G031082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 1 4 q11EdgeS005G031082P06LogH2 q11EdgeS005G031082P06LogH1 q11EdgeS005G031082P06LogH2_exact hBridge32
theorem q11EdgeS005G031082P06LogH0_exact : hsum (q11EdgeS005G031082P06LogY ^ 2) 0 6 = q11EdgeS005G031082P06LogH0 := by
  have hBridge1 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge8 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P06LogH0 = N3.frac (36954816413405909433713594503748938017741949869789787177871745024818074495887618349566763077416540514045344838760829349870012748) (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465) := by simp only [q11EdgeS005G031082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P06LogH1 = N3.frac (1938238779932087283457762302333396492132149875868854896926968732743926104338084383462251919727344105923) (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265) := by simp only [q11EdgeS005G031082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107363864095795687909321 : Int) * (1938238779932087283457762302333396492132149875868854896926968732743926104338084383462251919727344105923 : Int) * (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 : Int) = (208096804953829465593405981841475279555178503827696442757321422983947391401455833036305167143894580541146725682682823843008283 : Int) * 6384149776681882239297481 * 5755930060204654805302323764718339562568179353570298134549278078163731391340466344791847272248971412265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH1) = N3.frac (208096804953829465593405981841475279555178503827696442757321422983947391401455833036305167143894580541146725682682823843008283) (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 + (208096804953829465593405981841475279555178503827696442757321422983947391401455833036305167143894580541146725682682823843008283 : Int) * 1) * (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 : Int) = (36954816413405909433713594503748938017741949869789787177871745024818074495887618349566763077416540514045344838760829349870012748 : Int) * 1 * 36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH1)) = N3.frac (36954816413405909433713594503748938017741949869789787177871745024818074495887618349566763077416540514045344838760829349870012748) (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36954816413405909433713594503748938017741949869789787177871745024818074495887618349566763077416540514045344838760829349870012748 : Int) * 36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 = (36954816413405909433713594503748938017741949869789787177871745024818074495887618349566763077416540514045344838760829349870012748 : Int) * 36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P06LogY ^ 2) * q11EdgeS005G031082P06LogH1)) = q11EdgeS005G031082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 0 5 q11EdgeS005G031082P06LogH1 q11EdgeS005G031082P06LogH0 q11EdgeS005G031082P06LogH1_exact hBridge32
theorem q11EdgeS005G031082P06LogP0_exact : (q11EdgeS005G031082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P06LogP0 := by
  have hBridge1 : q11EdgeS005G031082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P06LogP1_exact : (q11EdgeS005G031082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P06LogP1 := by
  have hBridge1 : q11EdgeS005G031082P06LogP1 = N3.frac (107363864095795687909321) (6384149776681882239297481) := by simp only [q11EdgeS005G031082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge10 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (107363864095795687909321 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 1 * 6384149776681882239297481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P06LogP0 * (q11EdgeS005G031082P06LogY ^ 2)) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (107363864095795687909321 : Int) * 6384149776681882239297481 = (107363864095795687909321 : Int) * 6384149776681882239297481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P06LogP0 * (q11EdgeS005G031082P06LogY ^ 2)) = q11EdgeS005G031082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 0 q11EdgeS005G031082P06LogP0 q11EdgeS005G031082P06LogP1 q11EdgeS005G031082P06LogP0_exact hBridge19
theorem q11EdgeS005G031082P06LogP2_exact : (q11EdgeS005G031082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P06LogP2 := by
  have hBridge1 : q11EdgeS005G031082P06LogP2 = N3.frac (11526999313580486426142382174708029623918681041) (40757368371107326867003746835297859141768412945361) := by simp only [q11EdgeS005G031082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P06LogP1 = N3.frac (107363864095795687909321) (6384149776681882239297481) := by simp only [q11EdgeS005G031082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge10 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge9.trans hBridge8
  have hInt11 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40757368371107326867003746835297859141768412945361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107363864095795687909321 : Int) * (107363864095795687909321 : Int) * (40757368371107326867003746835297859141768412945361 : Int) = (11526999313580486426142382174708029623918681041 : Int) * 6384149776681882239297481 * 6384149776681882239297481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P06LogP1 * (q11EdgeS005G031082P06LogY ^ 2)) = N3.frac (11526999313580486426142382174708029623918681041) (40757368371107326867003746835297859141768412945361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40757368371107326867003746835297859141768412945361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40757368371107326867003746835297859141768412945361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11526999313580486426142382174708029623918681041 : Int) * 40757368371107326867003746835297859141768412945361 = (11526999313580486426142382174708029623918681041 : Int) * 40757368371107326867003746835297859141768412945361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P06LogP1 * (q11EdgeS005G031082P06LogY ^ 2)) = q11EdgeS005G031082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 1 q11EdgeS005G031082P06LogP1 q11EdgeS005G031082P06LogP2 q11EdgeS005G031082P06LogP1_exact hBridge19
theorem q11EdgeS005G031082P06LogP3_exact : (q11EdgeS005G031082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P06LogP3 := by
  have hBridge1 : q11EdgeS005G031082P06LogP3 = N3.frac (1237583187735585526484910434252182889999303242072624312107829129883161) (260201144184546051302703741803510285150365575784808834663147752594677935641) := by simp only [q11EdgeS005G031082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P06LogP2 = N3.frac (11526999313580486426142382174708029623918681041) (40757368371107326867003746835297859141768412945361) := by simp only [q11EdgeS005G031082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge10 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge9.trans hBridge8
  have hInt11 : (40757368371107326867003746835297859141768412945361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (260201144184546051302703741803510285150365575784808834663147752594677935641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11526999313580486426142382174708029623918681041 : Int) * (107363864095795687909321 : Int) * (260201144184546051302703741803510285150365575784808834663147752594677935641 : Int) = (1237583187735585526484910434252182889999303242072624312107829129883161 : Int) * 40757368371107326867003746835297859141768412945361 * 6384149776681882239297481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P06LogP2 * (q11EdgeS005G031082P06LogY ^ 2)) = N3.frac (1237583187735585526484910434252182889999303242072624312107829129883161) (260201144184546051302703741803510285150365575784808834663147752594677935641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (260201144184546051302703741803510285150365575784808834663147752594677935641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (260201144184546051302703741803510285150365575784808834663147752594677935641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1237583187735585526484910434252182889999303242072624312107829129883161 : Int) * 260201144184546051302703741803510285150365575784808834663147752594677935641 = (1237583187735585526484910434252182889999303242072624312107829129883161 : Int) * 260201144184546051302703741803510285150365575784808834663147752594677935641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P06LogP2 * (q11EdgeS005G031082P06LogY ^ 2)) = q11EdgeS005G031082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 2 q11EdgeS005G031082P06LogP2 q11EdgeS005G031082P06LogP3 q11EdgeS005G031082P06LogP2_exact hBridge19
theorem q11EdgeS005G031082P06LogP4_exact : (q11EdgeS005G031082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P06LogP4 := by
  have hBridge1 : q11EdgeS005G031082P06LogP4 = N3.frac (132871713175285005240035093627021362216453585558402196080969293292006755180076929941092843681) (1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321) := by simp only [q11EdgeS005G031082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P06LogP3 = N3.frac (1237583187735585526484910434252182889999303242072624312107829129883161) (260201144184546051302703741803510285150365575784808834663147752594677935641) := by simp only [q11EdgeS005G031082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge10 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge9.trans hBridge8
  have hInt11 : (260201144184546051302703741803510285150365575784808834663147752594677935641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1237583187735585526484910434252182889999303242072624312107829129883161 : Int) * (107363864095795687909321 : Int) * (1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321 : Int) = (132871713175285005240035093627021362216453585558402196080969293292006755180076929941092843681 : Int) * 260201144184546051302703741803510285150365575784808834663147752594677935641 * 6384149776681882239297481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P06LogP3 * (q11EdgeS005G031082P06LogY ^ 2)) = N3.frac (132871713175285005240035093627021362216453585558402196080969293292006755180076929941092843681) (1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132871713175285005240035093627021362216453585558402196080969293292006755180076929941092843681 : Int) * 1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321 = (132871713175285005240035093627021362216453585558402196080969293292006755180076929941092843681 : Int) * 1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P06LogP3 * (q11EdgeS005G031082P06LogY ^ 2)) = q11EdgeS005G031082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 3 q11EdgeS005G031082P06LogP3 q11EdgeS005G031082P06LogP4 q11EdgeS005G031082P06LogP3_exact hBridge19
theorem q11EdgeS005G031082P06LogP5_exact : (q11EdgeS005G031082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P06LogP5 := by
  have hBridge1 : q11EdgeS005G031082P06LogP5 = N3.frac (14265620555526844631146832741429886206085845851422363481546728062616129969590432482430172924000735886169489555850601) (10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401) := by simp only [q11EdgeS005G031082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P06LogP4 = N3.frac (132871713175285005240035093627021362216453585558402196080969293292006755180076929941092843681) (1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321) := by simp only [q11EdgeS005G031082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge10 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge9.trans hBridge8
  have hInt11 : (1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132871713175285005240035093627021362216453585558402196080969293292006755180076929941092843681 : Int) * (107363864095795687909321 : Int) * (10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401 : Int) = (14265620555526844631146832741429886206085845851422363481546728062616129969590432482430172924000735886169489555850601 : Int) * 1661163076538139914950165588663301461058637620078008119639041292399345278886137473244400367171420321 * 6384149776681882239297481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P06LogP4 * (q11EdgeS005G031082P06LogY ^ 2)) = N3.frac (14265620555526844631146832741429886206085845851422363481546728062616129969590432482430172924000735886169489555850601) (10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14265620555526844631146832741429886206085845851422363481546728062616129969590432482430172924000735886169489555850601 : Int) * 10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401 = (14265620555526844631146832741429886206085845851422363481546728062616129969590432482430172924000735886169489555850601 : Int) * 10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P06LogP4 * (q11EdgeS005G031082P06LogY ^ 2)) = q11EdgeS005G031082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 4 q11EdgeS005G031082P06LogP4 q11EdgeS005G031082P06LogP5 q11EdgeS005G031082P06LogP4_exact hBridge19
theorem q11EdgeS005G031082P06LogP6_exact : (q11EdgeS005G031082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P06LogP6 := by
  have hBridge1 : q11EdgeS005G031082P06LogP6 = N3.frac (1531612146565773529897622792036823795344115133030657578508642093699417283025474825089181983668352843721957113770197537271823604573511351921) (67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881) := by simp only [q11EdgeS005G031082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P06LogP5 = N3.frac (14265620555526844631146832741429886206085845851422363481546728062616129969590432482430172924000735886169489555850601) (10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401) := by simp only [q11EdgeS005G031082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge10 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge9.trans hBridge8
  have hInt11 : (10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14265620555526844631146832741429886206085845851422363481546728062616129969590432482430172924000735886169489555850601 : Int) * (107363864095795687909321 : Int) * (67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881 : Int) = (1531612146565773529897622792036823795344115133030657578508642093699417283025474825089181983668352843721957113770197537271823604573511351921 : Int) * 10605113884113154391953878361300855047095749311965971352125374776864105946460652962923653076557762174171485746920100007511401 * 6384149776681882239297481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P06LogP5 * (q11EdgeS005G031082P06LogY ^ 2)) = N3.frac (1531612146565773529897622792036823795344115133030657578508642093699417283025474825089181983668352843721957113770197537271823604573511351921) (67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1531612146565773529897622792036823795344115133030657578508642093699417283025474825089181983668352843721957113770197537271823604573511351921 : Int) * 67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881 = (1531612146565773529897622792036823795344115133030657578508642093699417283025474825089181983668352843721957113770197537271823604573511351921 : Int) * 67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P06LogP5 * (q11EdgeS005G031082P06LogY ^ 2)) = q11EdgeS005G031082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06LogY ^ 2) 5 q11EdgeS005G031082P06LogP5 q11EdgeS005G031082P06LogP6 q11EdgeS005G031082P06LogP5_exact hBridge19
def q11EdgeS005G031082P06LogPositive : QI := ⟨((143393621499 : Rat) / 549755813888), ((286787243013 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082P06LogPositive_exact : logPos q11EdgeS005G031082P06LogArgument q11EdgeS005G031082P06LogK = q11EdgeS005G031082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P06LogArgument q11EdgeS005G031082P06LogK q11EdgeS005G031082P06LogDown q11EdgeS005G031082P06LogUp q11EdgeS005G031082P06LogY q11EdgeS005G031082P06LogH0 q11EdgeS005G031082P06LogP6 q11EdgeS005G031082P06LogPositive
    q11EdgeS005G031082P06LogDown_exact q11EdgeS005G031082P06LogUp_exact q11EdgeS005G031082P06LogY_exact q11EdgeS005G031082P06LogH0_exact q11EdgeS005G031082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P06LogDown = N3.frac (1427175882915) (1099511627776) := by simp only [q11EdgeS005G031082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P06LogUp = N3.frac (356793970729) (274877906944) := by simp only [q11EdgeS005G031082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P06LogY = N3.frac (327664255139) (2526687510691) := by simp only [q11EdgeS005G031082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P06LogH0 = N3.frac (36954816413405909433713594503748938017741949869789787177871745024818074495887618349566763077416540514045344838760829349870012748) (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465) := by simp only [q11EdgeS005G031082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P06LogP6 = N3.frac (1531612146565773529897622792036823795344115133030657578508642093699417283025474825089181983668352843721957113770197537271823604573511351921) (67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881) := by simp only [q11EdgeS005G031082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1427175882915 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2526687510691 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2526687510691 ≤ (327664255139 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G031082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (327664255139 : Int) * (36954816413405909433713594503748938017741949869789787177871745024818074495887618349566763077416540514045344838760829349870012748 : Int) * (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 : Int) = (12108772393897138808658658237729180118645695170798148654146678236831143448679229385163501947112978139972884084262965204695047353545854511972 : Int) * 2526687510691 * 36746719608452079968120188521907462738186771365962090735114423601834127104486162516530457910272645933504198113078146526027004465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0) = N3.frac (12108772393897138808658658237729180118645695170798148654146678236831143448679229385163501947112978139972884084262965204695047353545854511972) (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (12108772393897138808658658237729180118645695170798148654146678236831143448679229385163501947112978139972884084262965204695047353545854511972 : Int) * (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 : Int) = (24217544787794277617317316475458360237291390341596297308293356473662286897358458770327003894225956279945768168525930409390094707091709023944 : Int) * 1 * 92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) = N3.frac (24217544787794277617317316475458360237291390341596297308293356473662286897358458770327003894225956279945768168525930409390094707091709023944) (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (171068456769367711885917958825826459785223634774092476995875688366706111779270795076734008701918807322247494763482225424870489382779356728721553029398157110198771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (327664255139 : Int) * (1531612146565773529897622792036823795344115133030657578508642093699417283025474825089181983668352843721957113770197537271823604573511351921 : Int) * (171068456769367711885917958825826459785223634774092476995875688366706111779270795076734008701918807322247494763482225424870489382779356728721553029398157110198771 : Int) = (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019 : Int) * 2526687510691 * 67704635434946923373349652872128160260935107101465949775784785144103089045900876181564891362627374285264100241808189473252681910301505202241338080881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) = N3.frac (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019) (171068456769367711885917958825826459785223634774092476995875688366706111779270795076734008701918807322247494763482225424870489382779356728721553029398157110198771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2526687510691 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (327664255139 : Int) * (327664255139 : Int) * (6384149776681882239297481 : Int) = (107363864095795687909321 : Int) * 2526687510691 * 2526687510691 := by decide +kernel
  have hBridge36 : (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) = N3.frac (107363864095795687909321) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G031082P06LogY ^ 2) = (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogY) := pow_two q11EdgeS005G031082P06LogY
  have hBridge38 : (q11EdgeS005G031082P06LogY ^ 2) = N3.frac (107363864095795687909321) (6384149776681882239297481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6384149776681882239297481 - (107363864095795687909321 : Int) * 1) * (6384149776681882239297481 : Int) = (6276785912586086551388160 : Int) * 1 * 6384149776681882239297481 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2)) = N3.frac (6276785912586086551388160) (6384149776681882239297481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (171068456769367711885917958825826459785223634774092476995875688366706111779270795076734008701918807322247494763482225424870489382779356728721553029398157110198771 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6384149776681882239297481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (168191555194979870206788723771919918503650377901627495128243720064682909578576374921408294530749137141457320995244242340689412793739099618059174012546135422402560 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6276785912586086551388160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019 : Int) * 6384149776681882239297481 * (168191555194979870206788723771919918503650377901627495128243720064682909578576374921408294530749137141457320995244242340689412793739099618059174012546135422402560 : Int) = (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019 : Int) * 171068456769367711885917958825826459785223634774092476995875688366706111779270795076734008701918807322247494763482225424870489382779356728721553029398157110198771 * (6276785912586086551388160 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))) = N3.frac (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019) (168191555194979870206788723771919918503650377901627495128243720064682909578576374921408294530749137141457320995244242340689412793739099618059174012546135422402560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (168191555194979870206788723771919918503650377901627495128243720064682909578576374921408294530749137141457320995244242340689412793739099618059174012546135422402560 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019 : Int) * (84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280 : Int) = (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019 : Int) * 1 * 168191555194979870206788723771919918503650377901627495128243720064682909578576374921408294530749137141457320995244242340689412793739099618059174012546135422402560 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2)))) = N3.frac (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019) (84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G031082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G031082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G031082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G031082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((356793970729 : Int) * 1099511627776 - (1427175882915 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G031082P06LogUp - q11EdgeS005G031082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1427175882915 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1427175882915 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1427175882915 : Int) = (1 : Int) * 1099511627776 * (1427175882915 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G031082P06LogUp - q11EdgeS005G031082P06LogDown) / q11EdgeS005G031082P06LogDown) = N3.frac (1) (1427175882915) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((24217544787794277617317316475458360237291390341596297308293356473662286897358458770327003894225956279945768168525930409390094707091709023944 : Int) * 84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280 - (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019 : Int) * 92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315) * (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) = (5066944798599062551897277510324135248148171729422386346553131422661461259639136118216910318213805262823611189866413500023344541375824468656755158721857749826600379 : Int) * 92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 * 84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) = N3.frac (5066944798599062551897277510324135248148171729422386346553131422661461259639136118216910318213805262823611189866413500023344541375824468656755158721857749826600379) (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G031082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5066944798599062551897277510324135248148171729422386346553131422661461259639136118216910318213805262823611189866413500023344541375824468656755158721857749826600379 : Int) * 1 + (0 : Int) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680) * (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) = (5066944798599062551897277510324135248148171729422386346553131422661461259639136118216910318213805262823611189866413500023344541375824468656755158721857749826600379 : Int) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) + ((q11EdgeS005G031082P06LogK : Rat) * L2.lo)) = N3.frac (5066944798599062551897277510324135248148171729422386346553131422661461259639136118216910318213805262823611189866413500023344541375824468656755158721857749826600379) (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((24217544787794277617317316475458360237291390341596297308293356473662286897358458770327003894225956279945768168525930409390094707091709023944 : Int) * 84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280 + (501854553166319080545267319079535369560820461251548311113399626106361009000885356924643123925509297345187550102814056067064271564777670896955361772019 : Int) * 92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315) * (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) = (5066944798830919355460116925536048749562917070159485399651346742395851886900274904375319353112990386077196485239890148170844635278808162119682442676251126965273157 : Int) * 92847477493539944138410865775119997745004972009689112807780137233567568755525033627547614835389141590835746244931521377399321353914392235315 * 84095777597489935103394361885959959251825188950813747564121860032341454789288187460704147265374568570728660497622121170344706396869549809029587006273067711201280 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) = N3.frac (5066944798830919355460116925536048749562917070159485399651346742395851886900274904375319353112990386077196485239890148170844635278808162119682442676251126965273157) (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1427175882915 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((5066944798830919355460116925536048749562917070159485399651346742395851886900274904375319353112990386077196485239890148170844635278808162119682442676251126965273157 : Int) * 1427175882915 + (1 : Int) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680) * (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) = (5066944798844530939608625942669928781679488755050464048471024954991450237365181643445995370221969321557543818754681501973246280166717024711602459955718451082887749 : Int) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 * 1427175882915 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) + ((q11EdgeS005G031082P06LogUp - q11EdgeS005G031082P06LogDown) / q11EdgeS005G031082P06LogDown)) = N3.frac (5066944798844530939608625942669928781679488755050464048471024954991450237365181643445995370221969321557543818754681501973246280166717024711602459955718451082887749) (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G031082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((5066944798844530939608625942669928781679488755050464048471024954991450237365181643445995370221969321557543818754681501973246280166717024711602459955718451082887749 : Int) * 1 + (0 : Int) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680) * (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Int) = (5066944798844530939608625942669928781679488755050464048471024954991450237365181643445995370221969321557543818754681501973246280166717024711602459955718451082887749 : Int) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) + ((q11EdgeS005G031082P06LogUp - q11EdgeS005G031082P06LogDown) / q11EdgeS005G031082P06LogDown)) + ((q11EdgeS005G031082P06LogK : Rat) * L2.hi)) = N3.frac (5066944798844530939608625942669928781679488755050464048471024954991450237365181643445995370221969321557543818754681501973246280166717024711602459955718451082887749) (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Nat) := by decide +kernel
  have hInt113 : (286787242998 : Int) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 ≤ (5066944798599062551897277510324135248148171729422386346553131422661461259639136118216910318213805262823611189866413500023344541375824468656755158721857749826600379 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (5066944798599062551897277510324135248148171729422386346553131422661461259639136118216910318213805262823611189866413500023344541375824468656755158721857749826600379 : Int) * 1099511627776 < ((286787242998 : Int)+1) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) + ((q11EdgeS005G031082P06LogK : Rat) * L2.lo))) = N3.frac (286787242998) 1099511627776 := root129_rdn_cert (286787242998 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 : Nat) := by decide +kernel
  have hInt117 : ((286787243013 : Int)-1) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 < (5066944798844530939608625942669928781679488755050464048471024954991450237365181643445995370221969321557543818754681501973246280166717024711602459955718451082887749 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (5066944798844530939608625942669928781679488755050464048471024954991450237365181643445995370221969321557543818754681501973246280166717024711602459955718451082887749 : Int) * 1099511627776 ≤ (286787243013 : Int) * 19426124625020175008884097595656750587171618647637975687312149667470876056325571303422658018301525339838320574950709990349627177676866005885834598449078641287495680 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) + ((q11EdgeS005G031082P06LogUp - q11EdgeS005G031082P06LogDown) / q11EdgeS005G031082P06LogDown)) + ((q11EdgeS005G031082P06LogK : Rat) * L2.hi))) = N3.frac (286787243013) 1099511627776 := root129_rup_cert (286787243013 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G031082P06LogPositive.lo = N3.frac (143393621499) (549755813888) := by simp only [q11EdgeS005G031082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G031082P06LogPositive.hi = N3.frac (286787243013) (1099511627776) := by simp only [q11EdgeS005G031082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (286787242998 : Int) * 549755813888 = (143393621499 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) + ((q11EdgeS005G031082P06LogK : Rat) * L2.lo))) = q11EdgeS005G031082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (286787243013 : Int) * 1099511627776 = (286787243013 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P06LogY * q11EdgeS005G031082P06LogP6) / ((1 : Rat) - (q11EdgeS005G031082P06LogY ^ 2))))) + ((q11EdgeS005G031082P06LogUp - q11EdgeS005G031082P06LogDown) / q11EdgeS005G031082P06LogDown)) + ((q11EdgeS005G031082P06LogK : Rat) * L2.hi))) = q11EdgeS005G031082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G031082P06LogValue : QI := ⟨((143393621499 : Rat) / 549755813888), ((286787243013 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082P06LogValue_exact : logI q11EdgeS005G031082P06LogArgument = q11EdgeS005G031082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P06LogArgument q11EdgeS005G031082P06LogK q11EdgeS005G031082P06LogPositive q11EdgeS005G031082P06LogValue q11EdgeS005G031082P06LogK_exact q11EdgeS005G031082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P06LogArgument = N3.frac (269105102186136307160323290914548772146321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (269105102186136307160323290914548772146321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P06LogPositive.lo = N3.frac (143393621499) (549755813888) := by simp only [q11EdgeS005G031082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P06LogPositive.hi = N3.frac (286787243013) (1099511627776) := by simp only [q11EdgeS005G031082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P06LogValue.lo = N3.frac (143393621499) (549755813888) := by simp only [q11EdgeS005G031082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P06LogValue.hi = N3.frac (286787243013) (1099511627776) := by simp only [q11EdgeS005G031082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (143393621499 : Int) * 549755813888 = (143393621499 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P06LogPositive.lo = q11EdgeS005G031082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (286787243013 : Int) * 1099511627776 = (286787243013 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P06LogPositive.hi = q11EdgeS005G031082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P06AtanMagnitude : Rat := ((473781985691380071639 : Rat) / 211271702365625000000)
def q11EdgeS005G031082P06AtanReduced : Rat := ((211271702365625000000 : Rat) / 473781985691380071639)
def q11EdgeS005G031082P06AtanRatio : Rat := ((-51238580960130071639 : Rat) / 1158835673748385143278)
def q11EdgeS005G031082P06AtanDown : Rat := ((-12153883599 : Rat) / 274877906944)
def q11EdgeS005G031082P06AtanUp : Rat := ((-48615534395 : Rat) / 1099511627776)
def q11EdgeS005G031082P06AtanIndex : Nat := 2
theorem q11EdgeS005G031082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P06AtanArgument = q11EdgeS005G031082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P06AtanArgument = N3.frac (-473781985691380071639) (211271702365625000000) := by simp only [q11EdgeS005G031082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-473781985691380071639 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P06AtanArgument) = N3.frac (473781985691380071639) (211271702365625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-473781985691380071639) (211271702365625000000))
  have hBridge8 : q11EdgeS005G031082P06AtanMagnitude = N3.frac (473781985691380071639) (211271702365625000000) := by simp only [q11EdgeS005G031082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (473781985691380071639 : Int) * 211271702365625000000 = (473781985691380071639 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P06AtanArgument) = q11EdgeS005G031082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P06AtanMagnitude = q11EdgeS005G031082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P06AtanMagnitude = N3.frac (473781985691380071639) (211271702365625000000) := by simp only [q11EdgeS005G031082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (473781985691380071639 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (473781985691380071639 : Int) = (211271702365625000000 : Int) * 1 * (473781985691380071639 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082P06AtanMagnitude) = N3.frac (211271702365625000000) (473781985691380071639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082P06AtanReduced = N3.frac (211271702365625000000) (473781985691380071639) := by simp only [q11EdgeS005G031082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 473781985691380071639 = (211271702365625000000 : Int) * 473781985691380071639 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082P06AtanMagnitude) = q11EdgeS005G031082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082P06AtanIndex_exact : atIdx q11EdgeS005G031082P06AtanReduced = q11EdgeS005G031082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P06AtanReduced = N3.frac (211271702365625000000) (473781985691380071639) := by simp only [q11EdgeS005G031082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (473781985691380071639 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 473781985691380071639 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (473781985691380071639 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 473781985691380071639 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (473781985691380071639 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (211271702365625000000 : Int) * 8 < (5 : Int) * 473781985691380071639 := by decide +kernel
  have hBridge37 : q11EdgeS005G031082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G031082P06AtanIndex]
theorem q11EdgeS005G031082P06AtanRatio_exact : (q11EdgeS005G031082P06AtanReduced - (q11EdgeS005G031082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P06AtanReduced * ((q11EdgeS005G031082P06AtanIndex : Rat) / 4)) = q11EdgeS005G031082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P06AtanReduced = N3.frac (211271702365625000000) (473781985691380071639) := by simp only [q11EdgeS005G031082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G031082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G031082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (947563971382760143278 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 2 - (1 : Int) * 473781985691380071639) * (947563971382760143278 : Int) = (-51238580960130071639 : Int) * 473781985691380071639 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P06AtanReduced - ((q11EdgeS005G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-51238580960130071639) (947563971382760143278) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (1 : Int) * (473781985691380071639 : Int) = (105635851182812500000 : Int) * 473781985691380071639 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P06AtanReduced * ((q11EdgeS005G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (105635851182812500000) (473781985691380071639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 473781985691380071639 + (105635851182812500000 : Int) * 1) * (473781985691380071639 : Int) = (579417836874192571639 : Int) * 1 * 473781985691380071639 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P06AtanReduced * ((q11EdgeS005G031082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (579417836874192571639) (473781985691380071639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947563971382760143278 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (473781985691380071639 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1158835673748385143278 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (579417836874192571639 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-51238580960130071639 : Int) * 473781985691380071639 * (1158835673748385143278 : Int) = (-51238580960130071639 : Int) * 947563971382760143278 * (579417836874192571639 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P06AtanReduced - ((q11EdgeS005G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P06AtanReduced * ((q11EdgeS005G031082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-51238580960130071639) (1158835673748385143278) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P06AtanRatio = N3.frac (-51238580960130071639) (1158835673748385143278) := by simp only [q11EdgeS005G031082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1158835673748385143278 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1158835673748385143278 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-51238580960130071639 : Int) * 1158835673748385143278 = (-51238580960130071639 : Int) * 1158835673748385143278 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P06AtanReduced - ((q11EdgeS005G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P06AtanReduced * ((q11EdgeS005G031082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P06AtanDown_exact : rdn q11EdgeS005G031082P06AtanRatio = q11EdgeS005G031082P06AtanDown := by
  have hBridge1 : q11EdgeS005G031082P06AtanRatio = N3.frac (-51238580960130071639) (1158835673748385143278) := by simp only [q11EdgeS005G031082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1158835673748385143278 : Nat) := by decide +kernel
  have hInt3 : (-48615534396 : Int) * 1158835673748385143278 ≤ (-51238580960130071639 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-51238580960130071639 : Int) * 1099511627776 < ((-48615534396 : Int)+1) * 1158835673748385143278 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P06AtanRatio) = N3.frac (-48615534396) 1099511627776 := root129_rdn_cert (-48615534396 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-48615534396 : Int) * 274877906944 = (-12153883599 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P06AtanRatio) = q11EdgeS005G031082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P06AtanUp_exact : rup q11EdgeS005G031082P06AtanRatio = q11EdgeS005G031082P06AtanUp := by
  have hBridge1 : q11EdgeS005G031082P06AtanRatio = N3.frac (-51238580960130071639) (1158835673748385143278) := by simp only [q11EdgeS005G031082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1158835673748385143278 : Nat) := by decide +kernel
  have hInt3 : ((-48615534395 : Int)-1) * 1158835673748385143278 < (-51238580960130071639 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-51238580960130071639 : Int) * 1099511627776 ≤ (-48615534395 : Int) * 1158835673748385143278 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P06AtanRatio) = N3.frac (-48615534395) 1099511627776 := root129_rup_cert (-48615534395 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P06AtanUp = N3.frac (-48615534395) (1099511627776) := by simp only [q11EdgeS005G031082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-48615534395 : Int) * 1099511627776 = (-48615534395 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P06AtanRatio) = q11EdgeS005G031082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P06AtanH0 : Rat := ((86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007 : Rat) / (35 * 2 ^ 380))
def q11EdgeS005G031082P06AtanH1 : Rat := ((1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259 : Rat) / (105 * 2 ^ 304))
def q11EdgeS005G031082P06AtanH2 : Rat := ((3015303856341814155315241442406900992657001208334996246959583699894167 : Rat) / (35 * 2 ^ 228))
def q11EdgeS005G031082P06AtanH3 : Rat := ((5700323744602166543066964570448121982272759605 : Rat) / (7 * 2 ^ 152))
def q11EdgeS005G031082P06AtanH4 : Rat := ((75437004455110471534117 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G031082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P06AtanP1 : Rat := ((147716886538041192801 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G031082P06AtanP2 : Rat := ((21820278568492535370067000522722854225601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G031082P06AtanP3 : Rat := ((3223223613530463747352975435552523179771816190371605191098401 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G031082P06AtanP4 : Rat := ((476124556806614648583152431550795623279842952335706039720152863758913221403811201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G031082P06AtanP5 : Rat := ((70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G031082P06AtanP6 : Rat := ((10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G031082P06AtanH6_exact : hsum (-q11EdgeS005G031082P06AtanDown ^ 2) 6 0 = q11EdgeS005G031082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge8 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (-147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P06AtanH5_exact : hsum (-q11EdgeS005G031082P06AtanDown ^ 2) 5 1 = q11EdgeS005G031082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge8 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (-147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-147716886538041192801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH6)) = q11EdgeS005G031082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P06AtanDown ^ 2) 5 0 q11EdgeS005G031082P06AtanH6 q11EdgeS005G031082P06AtanH5 q11EdgeS005G031082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b41367375201d8ea : q11EdgeS005G031082P06AtanH4 = N3.frac (75437004455110471534117) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanH4_exact : hsum (-q11EdgeS005G031082P06AtanDown ^ 2) 4 2 = q11EdgeS005G031082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge8 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (-147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P06AtanH4 = N3.frac (75437004455110471534117) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b41367375201d8ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-147716886538041192801 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-13428807867094653891 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH5) = N3.frac (-13428807867094653891) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-13428807867094653891 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75437004455110471534117 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH5)) = N3.frac (75437004455110471534117) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75437004455110471534117 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75437004455110471534117 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH5)) = q11EdgeS005G031082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P06AtanDown ^ 2) 4 1 q11EdgeS005G031082P06AtanH5 q11EdgeS005G031082P06AtanH4 q11EdgeS005G031082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6793cbcced23888e : q11EdgeS005G031082P06AtanH3 = N3.frac (5700323744602166543066964570448121982272759605) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanH3_exact : hsum (-q11EdgeS005G031082P06AtanDown ^ 2) 3 3 = q11EdgeS005G031082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge8 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (-147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P06AtanH3 = N3.frac (5700323744602166543066964570448121982272759605) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6793cbcced23888e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P06AtanH4 = N3.frac (75437004455110471534117) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b41367375201d8ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-147716886538041192801 : Int) * (75437004455110471534117 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-1238146603096140166597043907122651894032413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH4) = N3.frac (-1238146603096140166597043907122651894032413) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-1238146603096140166597043907122651894032413 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5700323744602166543066964570448121982272759605 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH4)) = N3.frac (5700323744602166543066964570448121982272759605) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5700323744602166543066964570448121982272759605 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5700323744602166543066964570448121982272759605 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH4)) = q11EdgeS005G031082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P06AtanDown ^ 2) 3 2 q11EdgeS005G031082P06AtanH4 q11EdgeS005G031082P06AtanH3 q11EdgeS005G031082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec2a995c9eb897ee : q11EdgeS005G031082P06AtanH2 = N3.frac (3015303856341814155315241442406900992657001208334996246959583699894167) (((35 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanH2_exact : hsum (-q11EdgeS005G031082P06AtanDown ^ 2) 2 4 = q11EdgeS005G031082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge8 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (-147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P06AtanH2 = N3.frac (3015303856341814155315241442406900992657001208334996246959583699894167) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ec2a995c9eb897ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P06AtanH3 = N3.frac (5700323744602166543066964570448121982272759605) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6793cbcced23888e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-147716886538041192801 : Int) * (5700323744602166543066964570448121982272759605 : Int) * (((7 * 2 ^ 228 : Nat) : Int) : Int) = (-842034075811500337492849467859528558071793397909574184804129603605 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH3) = N3.frac (-842034075811500337492849467859528558071793397909574184804129603605) (((7 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 228 : Nat) : Int) + (-842034075811500337492849467859528558071793397909574184804129603605 : Int) * 5) * (((35 * 2 ^ 228 : Nat) : Int) : Int) = (3015303856341814155315241442406900992657001208334996246959583699894167 : Int) * 5 * ((7 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH3)) = N3.frac (3015303856341814155315241442406900992657001208334996246959583699894167) (((35 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (3015303856341814155315241442406900992657001208334996246959583699894167 : Int) * ((35 * 2 ^ 228 : Nat) : Int) = (3015303856341814155315241442406900992657001208334996246959583699894167 : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH3)) = q11EdgeS005G031082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P06AtanDown ^ 2) 2 3 q11EdgeS005G031082P06AtanH3 q11EdgeS005G031082P06AtanH2 q11EdgeS005G031082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e70bf3bec221f43f : q11EdgeS005G031082P06AtanH1 = N3.frac (1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259) (((105 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanH1_exact : hsum (-q11EdgeS005G031082P06AtanDown ^ 2) 1 5 = q11EdgeS005G031082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge8 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (-147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P06AtanH1 = N3.frac (1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e70bf3bec221f43f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P06AtanH2 = N3.frac (3015303856341814155315241442406900992657001208334996246959583699894167) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ec2a995c9eb897ee
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-147716886538041192801 : Int) * (3015303856341814155315241442406900992657001208334996246959583699894167 : Int) * (((35 * 2 ^ 304 : Nat) : Int) : Int) = (-445411297624961822137492650708574539393517839076566762818816355910717662333416430142291767 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH2) = N3.frac (-445411297624961822137492650708574539393517839076566762818816355910717662333416430142291767) (((35 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 304 : Nat) : Int) + (-445411297624961822137492650708574539393517839076566762818816355910717662333416430142291767 : Int) * 3) * (((105 * 2 ^ 304 : Nat) : Int) : Int) = (1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259 : Int) * 3 * ((35 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH2)) = N3.frac (1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259) (((105 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259 : Int) * ((105 * 2 ^ 304 : Nat) : Int) = (1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259 : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH2)) = q11EdgeS005G031082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P06AtanDown ^ 2) 1 4 q11EdgeS005G031082P06AtanH2 q11EdgeS005G031082P06AtanH1 q11EdgeS005G031082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aad33b04e2ac8877 : q11EdgeS005G031082P06AtanH0 = N3.frac (86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007) (((35 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanH0_exact : hsum (-q11EdgeS005G031082P06AtanDown ^ 2) 0 6 = q11EdgeS005G031082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge8 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (-147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P06AtanH0 = N3.frac (86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aad33b04e2ac8877
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P06AtanH1 = N3.frac (1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e70bf3bec221f43f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-147716886538041192801 : Int) * (1139403912854437322843917107557126046570641746935694600067782202570721374880468306172275655259 : Int) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (-56103066172039697655669404346366670935370695741104803199451895051297449330937112503058995192958755875375409530153 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH1) = N3.frac (-56103066172039697655669404346366670935370695741104803199451895051297449330937112503058995192958755875375409530153) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 380 : Nat) : Int) + (-56103066172039697655669404346366670935370695741104803199451895051297449330937112503058995192958755875375409530153 : Int) * 1) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007 : Int) * 1 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH1)) = N3.frac (86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007 : Int) * ((35 * 2 ^ 380 : Nat) : Int) = (86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007 : Int) * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P06AtanDown ^ 2)) * q11EdgeS005G031082P06AtanH1)) = q11EdgeS005G031082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P06AtanDown ^ 2) 0 5 q11EdgeS005G031082P06AtanH1 q11EdgeS005G031082P06AtanH0 q11EdgeS005G031082P06AtanH1_exact hBridge33
theorem q11EdgeS005G031082P06AtanP0_exact : (q11EdgeS005G031082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a8c502fcab8bbacc : q11EdgeS005G031082P06AtanP1 = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanP1_exact : (q11EdgeS005G031082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P06AtanP1 = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a8c502fcab8bbacc
  have hBridge2 : q11EdgeS005G031082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge10 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (147716886538041192801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P06AtanP0 * (q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147716886538041192801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (147716886538041192801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P06AtanP0 * (q11EdgeS005G031082P06AtanDown ^ 2)) = q11EdgeS005G031082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06AtanDown ^ 2) 0 q11EdgeS005G031082P06AtanP0 q11EdgeS005G031082P06AtanP1 q11EdgeS005G031082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7eb737d299071a72 : q11EdgeS005G031082P06AtanP2 = N3.frac (21820278568492535370067000522722854225601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanP2_exact : (q11EdgeS005G031082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P06AtanP2 = N3.frac (21820278568492535370067000522722854225601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7eb737d299071a72
  have hBridge2 : q11EdgeS005G031082P06AtanP1 = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a8c502fcab8bbacc
  have hBridge3 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge10 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147716886538041192801 : Int) * (147716886538041192801 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (21820278568492535370067000522722854225601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P06AtanP1 * (q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (21820278568492535370067000522722854225601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21820278568492535370067000522722854225601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (21820278568492535370067000522722854225601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P06AtanP1 * (q11EdgeS005G031082P06AtanDown ^ 2)) = q11EdgeS005G031082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06AtanDown ^ 2) 1 q11EdgeS005G031082P06AtanP1 q11EdgeS005G031082P06AtanP2 q11EdgeS005G031082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b2367e415e0fbd4a : q11EdgeS005G031082P06AtanP3 = N3.frac (3223223613530463747352975435552523179771816190371605191098401) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanP3_exact : (q11EdgeS005G031082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P06AtanP3 = N3.frac (3223223613530463747352975435552523179771816190371605191098401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b2367e415e0fbd4a
  have hBridge2 : q11EdgeS005G031082P06AtanP2 = N3.frac (21820278568492535370067000522722854225601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7eb737d299071a72
  have hBridge3 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge10 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21820278568492535370067000522722854225601 : Int) * (147716886538041192801 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3223223613530463747352975435552523179771816190371605191098401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P06AtanP2 * (q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (3223223613530463747352975435552523179771816190371605191098401) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3223223613530463747352975435552523179771816190371605191098401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3223223613530463747352975435552523179771816190371605191098401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P06AtanP2 * (q11EdgeS005G031082P06AtanDown ^ 2)) = q11EdgeS005G031082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06AtanDown ^ 2) 2 q11EdgeS005G031082P06AtanP2 q11EdgeS005G031082P06AtanP3 q11EdgeS005G031082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_788cc519f716adf9 : q11EdgeS005G031082P06AtanP4 = N3.frac (476124556806614648583152431550795623279842952335706039720152863758913221403811201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanP4_exact : (q11EdgeS005G031082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P06AtanP4 = N3.frac (476124556806614648583152431550795623279842952335706039720152863758913221403811201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_788cc519f716adf9
  have hBridge2 : q11EdgeS005G031082P06AtanP3 = N3.frac (3223223613530463747352975435552523179771816190371605191098401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b2367e415e0fbd4a
  have hBridge3 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge10 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3223223613530463747352975435552523179771816190371605191098401 : Int) * (147716886538041192801 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (476124556806614648583152431550795623279842952335706039720152863758913221403811201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P06AtanP3 * (q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (476124556806614648583152431550795623279842952335706039720152863758913221403811201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476124556806614648583152431550795623279842952335706039720152863758913221403811201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (476124556806614648583152431550795623279842952335706039720152863758913221403811201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P06AtanP3 * (q11EdgeS005G031082P06AtanDown ^ 2)) = q11EdgeS005G031082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06AtanDown ^ 2) 3 q11EdgeS005G031082P06AtanP3 q11EdgeS005G031082P06AtanP4 q11EdgeS005G031082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd409199138e0b66 : q11EdgeS005G031082P06AtanP5 = N3.frac (70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanP5_exact : (q11EdgeS005G031082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P06AtanP5 = N3.frac (70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dd409199138e0b66
  have hBridge2 : q11EdgeS005G031082P06AtanP4 = N3.frac (476124556806614648583152431550795623279842952335706039720152863758913221403811201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_788cc519f716adf9
  have hBridge3 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge10 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476124556806614648583152431550795623279842952335706039720152863758913221403811201 : Int) * (147716886538041192801 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P06AtanP4 * (q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P06AtanP4 * (q11EdgeS005G031082P06AtanDown ^ 2)) = q11EdgeS005G031082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06AtanDown ^ 2) 4 q11EdgeS005G031082P06AtanP4 q11EdgeS005G031082P06AtanP5 q11EdgeS005G031082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0d6214f20b73e62 : q11EdgeS005G031082P06AtanP6 = N3.frac (10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanP6_exact : (q11EdgeS005G031082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P06AtanP6 = N3.frac (10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e0d6214f20b73e62
  have hBridge2 : q11EdgeS005G031082P06AtanP5 = N3.frac (70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dd409199138e0b66
  have hBridge3 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12153883599 : Int) * (-12153883599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147716886538041192801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P06AtanDown ^ 2) = (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanDown) := pow_two q11EdgeS005G031082P06AtanDown
  have hBridge10 : (q11EdgeS005G031082P06AtanDown ^ 2) = N3.frac (147716886538041192801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70331637135777844556766018262450459197721090858133868693509959071979846864901253283196068273444364001 : Int) * (147716886538041192801 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P06AtanP5 * (q11EdgeS005G031082P06AtanDown ^ 2)) = N3.frac (10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P06AtanP5 * (q11EdgeS005G031082P06AtanDown ^ 2)) = q11EdgeS005G031082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P06AtanDown ^ 2) 5 q11EdgeS005G031082P06AtanP5 q11EdgeS005G031082P06AtanP6 q11EdgeS005G031082P06AtanP5_exact hBridge19
def q11EdgeS005G031082P06AtanSeries : QI := ⟨((-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553 : Rat) / (35 * 2 ^ 494)), ((-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503 : Rat) / (35 * 2 ^ 494))⟩
def q11EdgeS005G031082P06AtanShifted : QI := ⟨((71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591 : Rat) / (3337860107421875 * 2 ^ 494)), ((14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917 : Rat) / (667572021484375 * 2 ^ 494))⟩
def q11EdgeS005G031082P06AtanPositive : QI := ⟨((39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507 : Rat) / (667572021484375 * 2 ^ 494)), ((196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249 : Rat) / (3337860107421875 * 2 ^ 494))⟩
def q11EdgeS005G031082P06AtanValue : QI := ⟨((-1265906779005 : Rat) / 1099511627776), ((-1265906779003 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6a58e2565d2343c0 : q11EdgeS005G031082P06AtanSeries.lo = N3.frac (-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553) (((35 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e8a9aa2649f40c0 : q11EdgeS005G031082P06AtanSeries.hi = N3.frac (-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503) (((35 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanSeries_exact : atser q11EdgeS005G031082P06AtanRatio = q11EdgeS005G031082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P06AtanRatio q11EdgeS005G031082P06AtanDown q11EdgeS005G031082P06AtanUp q11EdgeS005G031082P06AtanH0 q11EdgeS005G031082P06AtanP6 q11EdgeS005G031082P06AtanSeries
    q11EdgeS005G031082P06AtanDown_exact q11EdgeS005G031082P06AtanUp_exact q11EdgeS005G031082P06AtanH0_exact q11EdgeS005G031082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P06AtanDown = N3.frac (-12153883599) (274877906944) := by simp only [q11EdgeS005G031082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P06AtanUp = N3.frac (-48615534395) (1099511627776) := by simp only [q11EdgeS005G031082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P06AtanH0 = N3.frac (86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aad33b04e2ac8877
  have hBridge7 : q11EdgeS005G031082P06AtanP6 = N3.frac (10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e0d6214f20b73e62
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-12153883599 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-12153883599 : Int) * (86135785488440883579204730814717788527676558958402059782937439926736218925819211099965648437367794208389123319266007 : Int) * (((35 * 2 ^ 418 : Nat) : Int) : Int) = (-1046884310534943859014364795312208437800078487501279317643660851168607092801787507426991244006324412760147754120015563195519193 : Int) * 274877906944 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanH0) = N3.frac (-1046884310534943859014364795312208437800078487501279317643660851168607092801787507426991244006324412760147754120015563195519193) (((35 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G031082P06AtanDown) = N3.frac (12153883599) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12153883599) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12153883599 : Int) * (10389170462820380321898545126619466182949612373998640080763422948893122700100803656315789950367227967875659125808864756801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (126268768495287859677265068156381708355086427275749525725894601577652339188649753205215712242497276025858072320483038976492797606799 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G031082P06AtanDown) * q11EdgeS005G031082P06AtanP6) = N3.frac (126268768495287859677265068156381708355086427275749525725894601577652339188649753205215712242497276025858072320483038976492797606799) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (126268768495287859677265068156381708355086427275749525725894601577652339188649753205215712242497276025858072320483038976492797606799 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9712982191945219975174236012029362181160494405826886594299584736742487629896134861939670172499790463527544024652541459730215200523 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G031082P06AtanDown) * q11EdgeS005G031082P06AtanP6) / (13 : Rat)) = N3.frac (9712982191945219975174236012029362181160494405826886594299584736742487629896134861939670172499790463527544024652541459730215200523) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt33 : ((-1046884310534943859014364795312208437800078487501279317643660851168607092801787507426991244006324412760147754120015563195519193 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (9712982191945219975174236012029362181160494405826886594299584736742487629896134861939670172499790463527544024652541459730215200523 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((35 * 2 ^ 494 : Nat) : Int) : Int) = (-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanH0) - (((-q11EdgeS005G031082P06AtanDown) * q11EdgeS005G031082P06AtanP6) / (13 : Rat))) = N3.frac (-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553) (((35 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt38 : ((-1046884310534943859014364795312208437800078487501279317643660851168607092801787507426991244006324412760147754120015563195519193 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (9712982191945219975174236012029362181160494405826886594299584736742487629896134861939670172499790463527544024652541459730215200523 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((35 * 2 ^ 494 : Nat) : Int) : Int) = (-79100342072197060452226755157934485195584255935350579053764739645656203915816891994906073962756540477696435683055162636969687913111482625060939458943 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanH0) + (((-q11EdgeS005G031082P06AtanDown) * q11EdgeS005G031082P06AtanP6) / (13 : Rat))) = N3.frac (-79100342072197060452226755157934485195584255935350579053764739645656203915816891994906073962756540477696435683055162636969687913111482625060939458943) (((35 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-48615534395 : Int) * 274877906944 - (-12153883599 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G031082P06AtanUp - q11EdgeS005G031082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt48 : ((-79100342072197060452226755157934485195584255935350579053764739645656203915816891994906073962756540477696435683055162636969687913111482625060939458943 : Int) * 1099511627776 + (1 : Int) * ((35 * 2 ^ 494 : Nat) : Int)) * (((35 * 2 ^ 494 : Nat) : Int) : Int) = (-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503 : Int) * ((35 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanH0) + (((-q11EdgeS005G031082P06AtanDown) * q11EdgeS005G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P06AtanUp - q11EdgeS005G031082P06AtanDown)) = N3.frac (-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503) (((35 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G031082P06AtanSeries.lo = N3.frac (-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553) (((35 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a58e2565d2343c0
  have hBridge53 : q11EdgeS005G031082P06AtanSeries.hi = N3.frac (-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503) (((35 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e8a9aa2649f40c0
  have hInt54 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt55 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt56 : (-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553 : Int) * ((35 * 2 ^ 494 : Nat) : Int) = (-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553 : Int) * ((35 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanH0) - (((-q11EdgeS005G031082P06AtanDown) * q11EdgeS005G031082P06AtanP6) / (13 : Rat))) = q11EdgeS005G031082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt59 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt60 : (-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503 : Int) * ((35 * 2 ^ 494 : Nat) : Int) = (-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503 : Int) * ((35 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G031082P06AtanDown * q11EdgeS005G031082P06AtanH0) + (((-q11EdgeS005G031082P06AtanDown) * q11EdgeS005G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P06AtanUp - q11EdgeS005G031082P06AtanDown)) = q11EdgeS005G031082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4dd2f042efb7bfa2 : q11EdgeS005G031082P06AtanShifted.lo = N3.frac (71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c44cd50f29162b5 : q11EdgeS005G031082P06AtanShifted.hi = N3.frac (14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanShifted_exact : atanS q11EdgeS005G031082P06AtanReduced = q11EdgeS005G031082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P06AtanReduced q11EdgeS005G031082P06AtanRatio q11EdgeS005G031082P06AtanIndex q11EdgeS005G031082P06AtanSeries q11EdgeS005G031082P06AtanShifted
    q11EdgeS005G031082P06AtanIndex_exact q11EdgeS005G031082P06AtanRatio_exact q11EdgeS005G031082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P06AtanSeries.lo = N3.frac (-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553) (((35 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a58e2565d2343c0
  have hBridge9 : q11EdgeS005G031082P06AtanSeries.hi = N3.frac (-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503) (((35 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e8a9aa2649f40c0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt12 : (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt13 : ((463647609000806116214 : Int) * ((35 * 2 ^ 494 : Nat) : Int) + (-79100342072197061132135508594099883457780776777405931734999348053538265516787823566880208055485980813473347758040495083897769638789384806176003495553 : Int) * 1000000000000000000000) * (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) = (71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591 : Int) * 1000000000000000000000 * ((35 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G031082P06AtanSeries.lo) = N3.frac (71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((35 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt17 : (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt18 : ((463647609000806116215 : Int) * ((35 * 2 ^ 494 : Nat) : Int) + (-79100342070568941709804595723103999865915125778398422405825147190625665869652259989532062614505872524097605296199054588571651674540365117412842629503 : Int) * 1000000000000000000000) * (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) = (14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917 : Int) * 1000000000000000000000 * ((35 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G031082P06AtanSeries.hi) = N3.frac (14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P06AtanShifted.lo = N3.frac (71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4dd2f042efb7bfa2
  have hBridge21 : q11EdgeS005G031082P06AtanShifted.hi = N3.frac (14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c44cd50f29162b5
  have hInt22 : (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt23 : (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt24 : (71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591 : Int) * ((3337860107421875 * 2 ^ 494 : Nat) : Int) = (71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591 : Int) * ((3337860107421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G031082P06AtanSeries.lo) = q11EdgeS005G031082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt27 : (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt28 : (14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917 : Int) * ((667572021484375 * 2 ^ 494 : Nat) : Int) = (14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917 : Int) * ((667572021484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G031082P06AtanSeries.hi) = q11EdgeS005G031082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5ae43cbb41fd3802 : q11EdgeS005G031082P06AtanPositive.lo = N3.frac (39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_045dd822d07c148e : q11EdgeS005G031082P06AtanPositive.hi = N3.frac (196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P06AtanPositive_exact : atanP q11EdgeS005G031082P06AtanMagnitude = q11EdgeS005G031082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P06AtanMagnitude q11EdgeS005G031082P06AtanReduced q11EdgeS005G031082P06AtanShifted q11EdgeS005G031082P06AtanPositive
    q11EdgeS005G031082P06AtanReduced_exact q11EdgeS005G031082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P06AtanMagnitude = N3.frac (473781985691380071639) (211271702365625000000) := by simp only [q11EdgeS005G031082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (473781985691380071639 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082P06AtanShifted.lo = N3.frac (71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4dd2f042efb7bfa2
  have hBridge24 : q11EdgeS005G031082P06AtanShifted.hi = N3.frac (14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c44cd50f29162b5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt32 : (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt33 : ((157079632679489661923 : Int) * ((667572021484375 * 2 ^ 494 : Nat) : Int) - (14322122517576675962416391213996162724517857975939659947694414066735590984377317039105297600350607917383718348037792909832684858725292124677060030771193159840361917 : Int) * 100000000000000000000) * (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) = (39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507 : Int) * 100000000000000000000 * ((667572021484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P06AtanShifted.hi) = N3.frac (39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt42 : (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt43 : ((314159265358979323847 : Int) * ((3337860107421875 * 2 ^ 494 : Nat) : Int) - (71610612587728110244199318248812954909722591222237123570455381320974784078391765693241892644727042931780811474992911107994829063559085525862914885337181173735840591 : Int) * 200000000000000000000) * (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) = (196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249 : Int) * 200000000000000000000 * ((3337860107421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P06AtanShifted.lo) = N3.frac (196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082P06AtanPositive.lo = N3.frac (39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ae43cbb41fd3802
  have hBridge46 : q11EdgeS005G031082P06AtanPositive.hi = N3.frac (196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_045dd822d07c148e
  have hInt47 : (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt48 : (((667572021484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt49 : (39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507 : Int) * ((667572021484375 * 2 ^ 494 : Nat) : Int) = (39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507 : Int) * ((667572021484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P06AtanShifted.hi) = q11EdgeS005G031082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt52 : (((3337860107421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt53 : (196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249 : Int) * ((3337860107421875 * 2 ^ 494 : Nat) : Int) = (196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249 : Int) * ((3337860107421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P06AtanShifted.lo) = q11EdgeS005G031082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082P06AtanValue_exact : atanI q11EdgeS005G031082P06AtanArgument = q11EdgeS005G031082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P06AtanArgument q11EdgeS005G031082P06AtanMagnitude q11EdgeS005G031082P06AtanPositive q11EdgeS005G031082P06AtanValue
    q11EdgeS005G031082P06AtanMagnitude_exact q11EdgeS005G031082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P06AtanArgument = N3.frac (-473781985691380071639) (211271702365625000000) := by simp only [q11EdgeS005G031082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-473781985691380071639 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P06AtanPositive.lo = N3.frac (39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ae43cbb41fd3802
  have hBridge10 : q11EdgeS005G031082P06AtanPositive.hi = N3.frac (196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_045dd822d07c148e
  have hBridge11 : (-q11EdgeS005G031082P06AtanPositive.hi) = N3.frac (-196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249) (((3337860107421875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249) (((3337860107421875 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((3337860107421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 3337860107421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt13 : (-1265906779005 : Int) * ((3337860107421875 * 2 ^ 494 : Nat) : Int) ≤ (-196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76881746854418676153653681070531216352159060971031778185109003981879310016345609925564730822195316355437519211399323948091332980383383599569014973546081251047243776 rfl
  have hInt14 : (-196556716256768598614604552358643859066351156420416382638714844749301052452821059284009945135066519867344418418828275830649229212921029701838320085453638698733315249 : Int) * 1099511627776 < ((-1265906779005 : Int)+1) * ((3337860107421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93838876990987149000027417433782565993467399955958831627501142247633206950360322424764509189089400817365516084302600741503478189577694503118729026453918748952756223 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P06AtanPositive.hi)) = N3.frac (-1265906779005) 1099511627776 := root129_rdn_cert (-1265906779005 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P06AtanPositive.lo) = N3.frac (-39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507) (((667572021484375 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507) (((667572021484375 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((667572021484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt18 : ((-1265906779003 : Int)-1) * ((667572021484375 * 2 ^ 494 : Nat) : Int) < (-39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15376363854854929315377740450569444009870696997424916341040822048125605138081750298705847965262778599087880544873604478839871399717929696201852569809301553511661567 rfl
  have hInt19 : (-39311343251322665809173662283649794245543210454086727511794004686392585712052637810115557438641398710090998390715159760723323761275028996173592152217009736550781507 : Int) * 1099511627776 ≤ (-1265906779003 : Int) * ((667572021484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18767760914226235715358479250293312459254595187973205621481207197776898255259436171360000036994164835472726514266780459079090834274285924335696230190698446488338432 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P06AtanPositive.lo)) = N3.frac (-1265906779003) 1099511627776 := root129_rup_cert (-1265906779003 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P06AtanValue.lo = N3.frac (-1265906779005) (1099511627776) := by simp only [q11EdgeS005G031082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P06AtanValue.hi = N3.frac (-1265906779003) (1099511627776) := by simp only [q11EdgeS005G031082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1265906779005 : Int) * 1099511627776 = (-1265906779005 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P06AtanPositive.hi)) = q11EdgeS005G031082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1265906779003 : Int) * 1099511627776 = (-1265906779003 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P06AtanPositive.lo)) = q11EdgeS005G031082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P06 : EV := ⟨⟨((203745606439 : Rat) / 549755813888), ((50936401611 : Rat) / 137438953472)⟩, ⟨((143393621499 : Rat) / 1099511627776), ((286787243013 : Rat) / 2199023255552)⟩, ⟨((-1265906779005 : Rat) / 1099511627776), ((-1265906779003 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G031082P06AtU_exact : edge q11EdgeS005G031082P06U q11EdgeS005G031082Y = q11EdgeS005G031082P06 := by
  refine q11Edge082_exact q11EdgeS005G031082P06U q11EdgeS005G031082Y q11EdgeS005G031082P06LogArgument q11EdgeS005G031082P06AtanArgument q11EdgeS005G031082P06LogValue q11EdgeS005G031082P06AtanValue q11EdgeS005G031082P06
    q11EdgeS005G031082P06LogArgument_exact q11EdgeS005G031082P06AtanArgument_exact q11EdgeS005G031082P06LogValue_exact q11EdgeS005G031082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P06U = N3.frac (-473781985691380071639) (455325664616049445000) := by simp only [q11EdgeS005G031082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-473781985691380071639 : Int) * 1 < (0 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P06LogValue.lo = N3.frac (143393621499) (549755813888) := by simp only [q11EdgeS005G031082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P06LogValue.hi = N3.frac (286787243013) (1099511627776) := by simp only [q11EdgeS005G031082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (143393621499 : Int) * (1099511627776 : Int) = (143393621499 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.lo) = N3.frac (143393621499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (286787243013 : Int) * (2199023255552 : Int) = (286787243013 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.hi) = N3.frac (286787243013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P06AtanValue.lo = N3.frac (-1265906779005) (1099511627776) := by simp only [q11EdgeS005G031082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P06AtanValue.hi = N3.frac (-1265906779003) (1099511627776) := by simp only [q11EdgeS005G031082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((286787243013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1912236012539 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1912236012539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-473781985691380071639 : Int) * (-1912236012539 : Int) * (1001271725340363142652902768640000 : Int) = (905982975131294181254889522281421 : Int) * 455325664616049445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.hi) - (1 : Rat))) = N3.frac (905982975131294181254889522281421) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-1265906779005 : Int) * (12515896566754539283161284608 : Int) = (-6686257005914284564592578125 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P06AtanValue.lo) = N3.frac (-6686257005914284564592578125) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((905982975131294181254889522281421 : Int) * 12515896566754539283161284608 + (-6686257005914284564592578125 : Int) * 1001271725340363142652902768640000) * (1001271725340363142652902768640000 : Int) = (371082414658151416087483272281421 : Int) * 1001271725340363142652902768640000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P06AtanValue.lo)) = N3.frac (371082414658151416087483272281421) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((143393621499 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-956118006277 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.lo) - (1 : Rat)) = N3.frac (-956118006277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-473781985691380071639 : Int) * (-956118006277 : Int) * (500635862670181571326451384320000 : Int) = (452991487569200455520130111678003 : Int) * 455325664616049445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.lo) - (1 : Rat))) = N3.frac (452991487569200455520130111678003) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-1265906779003 : Int) * (12515896566754539283161284608 : Int) = (-6686257005903720979474296875 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P06AtanValue.hi) = N3.frac (-6686257005903720979474296875) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((452991487569200455520130111678003 : Int) * 12515896566754539283161284608 + (-6686257005903720979474296875 : Int) * 500635862670181571326451384320000) * (500635862670181571326451384320000 : Int) = (185541207333051616341158236678003 : Int) * 500635862670181571326451384320000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P06AtanValue.hi)) = N3.frac (185541207333051616341158236678003) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1001271725340363142652902768640000 : Nat) := by decide +kernel
  have hInt79 : (407491212878 : Int) * 1001271725340363142652902768640000 ≤ (371082414658151416087483272281421 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (371082414658151416087483272281421 : Int) * 1099511627776 < ((407491212878 : Int)+1) * 1001271725340363142652902768640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P06AtanValue.lo))) = N3.frac (407491212878) 1099511627776 := root129_rdn_cert (407491212878 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (500635862670181571326451384320000 : Nat) := by decide +kernel
  have hInt83 : ((407491212888 : Int)-1) * 500635862670181571326451384320000 < (185541207333051616341158236678003 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (185541207333051616341158236678003 : Int) * 1099511627776 ≤ (407491212888 : Int) * 500635862670181571326451384320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P06AtanValue.hi))) = N3.frac (407491212888) 1099511627776 := root129_rup_cert (407491212888 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P06.g.lo = N3.frac (203745606439) (549755813888) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (407491212878 : Int) * 549755813888 = (203745606439 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P06AtanValue.lo))) = q11EdgeS005G031082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P06.g.hi = N3.frac (50936401611) (137438953472) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (407491212888 : Int) * 137438953472 = (50936401611 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P06AtanValue.hi))) = q11EdgeS005G031082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P06.l.lo = N3.frac (143393621499) (1099511627776) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (143393621499 : Int) * 1099511627776 = (143393621499 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.lo) = q11EdgeS005G031082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P06.l.hi = N3.frac (286787243013) (2199023255552) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (286787243013 : Int) * 2199023255552 = (286787243013 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P06LogValue.hi) = q11EdgeS005G031082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P06.a.lo = N3.frac (-1265906779005) (1099511627776) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1265906779005 : Int) * 1099511627776 = (-1265906779005 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P06AtanValue.lo = q11EdgeS005G031082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P06.a.hi = N3.frac (-1265906779003) (1099511627776) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1265906779003 : Int) * 1099511627776 = (-1265906779003 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P06AtanValue.hi = q11EdgeS005G031082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P06_exact : edge (q11EdgeS005G031082X - pinnedEdge 6) q11EdgeS005G031082Y = q11EdgeS005G031082P06 := by
  rw [q11EdgeS005G031082P06U_exact]
  exact q11EdgeS005G031082P06AtU_exact

end Li2Lean.P0.Q11Data
end
