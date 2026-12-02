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

def q11EdgeS005G031082P07U : Rat := ((-66337211721048281533 : Rat) / 56915708077006180625)
def q11EdgeS005G031082P07LogArgument : Rat := ((5098058974868017322350636362458053830089 : Rat) / 3239397825906986587225466854450125390625)
def q11EdgeS005G031082P07AtanArgument : Rat := ((-66337211721048281533 : Rat) / 26408962795703125000)
theorem q11EdgeS005G031082P07U_exact : q11EdgeS005G031082X - pinnedEdge 7 = q11EdgeS005G031082P07U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56915708077006180625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (36 : Int) * 455325664616049445000) * (56915708077006180625 : Int) = (-66337211721048281533 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 7) = N3.frac (-66337211721048281533) (56915708077006180625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P07U = N3.frac (-66337211721048281533) (56915708077006180625) := by simp only [q11EdgeS005G031082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (56915708077006180625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (56915708077006180625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-66337211721048281533 : Int) * 56915708077006180625 = (-66337211721048281533 : Int) * 56915708077006180625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 7) = q11EdgeS005G031082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P07LogArgument_exact : q11EdgeS005G031082P07U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P07LogArgument := by
  have hBridge1 : q11EdgeS005G031082P07U = N3.frac (-66337211721048281533) (56915708077006180625) := by simp only [q11EdgeS005G031082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (56915708077006180625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (56915708077006180625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66337211721048281533 : Int) * (-66337211721048281533 : Int) * (3239397825906986587225466854450125390625 : Int) = (4400625658923185506394673227692428830089 : Int) * 56915708077006180625 * 56915708077006180625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P07U * q11EdgeS005G031082P07U) = N3.frac (4400625658923185506394673227692428830089) (3239397825906986587225466854450125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07U ^ 2) = (q11EdgeS005G031082P07U * q11EdgeS005G031082P07U) := pow_two q11EdgeS005G031082P07U
  have hBridge8 : (q11EdgeS005G031082P07U ^ 2) = N3.frac (4400625658923185506394673227692428830089) (3239397825906986587225466854450125390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42254340473125000 : Int) * (42254340473125000 : Int) * (8292858434321885663297195147392321 : Int) = (1785429288818769448847265625000000 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G031082Y * q11EdgeS005G031082Y) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G031082Y ^ 2) = (q11EdgeS005G031082Y * q11EdgeS005G031082Y) := pow_two q11EdgeS005G031082Y
  have hBridge16 : (q11EdgeS005G031082Y ^ 2) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := hBridge15.trans hBridge14
  have hInt17 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4400625658923185506394673227692428830089 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 3239397825906986587225466854450125390625) * (3239397825906986587225466854450125390625 : Int) = (5098058974868017322350636362458053830089 : Int) * 3239397825906986587225466854450125390625 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P07U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (5098058974868017322350636362458053830089) (3239397825906986587225466854450125390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P07LogArgument = N3.frac (5098058974868017322350636362458053830089) (3239397825906986587225466854450125390625) := by simp only [q11EdgeS005G031082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5098058974868017322350636362458053830089 : Int) * 3239397825906986587225466854450125390625 = (5098058974868017322350636362458053830089 : Int) * 3239397825906986587225466854450125390625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P07U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P07AtanArgument_exact : q11EdgeS005G031082P07U / q11EdgeS005G031082Y = q11EdgeS005G031082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P07U = N3.frac (-66337211721048281533) (56915708077006180625) := by simp only [q11EdgeS005G031082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (56915708077006180625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26408962795703125000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66337211721048281533 : Int) * 91065132923209889 * (26408962795703125000 : Int) = (-66337211721048281533 : Int) * 56915708077006180625 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P07U / q11EdgeS005G031082Y) = N3.frac (-66337211721048281533) (26408962795703125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P07AtanArgument = N3.frac (-66337211721048281533) (26408962795703125000) := by simp only [q11EdgeS005G031082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26408962795703125000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26408962795703125000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-66337211721048281533 : Int) * 26408962795703125000 = (-66337211721048281533 : Int) * 26408962795703125000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P07U / q11EdgeS005G031082Y) = q11EdgeS005G031082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P07LogK : Int := 1
def q11EdgeS005G031082P07LogDown : Rat := ((865187825515 : Rat) / 1099511627776)
def q11EdgeS005G031082P07LogUp : Rat := ((216296956379 : Rat) / 274877906944)
def q11EdgeS005G031082P07LogY : Rat := ((-234323802261 : Rat) / 1964699453291)
theorem q11EdgeS005G031082P07LogK_exact : logRed q11EdgeS005G031082P07LogArgument = q11EdgeS005G031082P07LogK := by
  have hBridge1 : q11EdgeS005G031082P07LogArgument = N3.frac (5098058974868017322350636362458053830089) (3239397825906986587225466854450125390625) := by simp only [q11EdgeS005G031082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3239397825906986587225466854450125390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-154004441824469855068511406006546820941 : Int) * 5098058974868017322350636362458053830089 + (242367183349255417915733911510143839158 : Int) * 3239397825906986587225466854450125390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P07LogArgument.num = (5098058974868017322350636362458053830089 : Int) ∧ q11EdgeS005G031082P07LogArgument.den = (3239397825906986587225466854450125390625 : Nat) := N3.canonical hInt2 (-154004441824469855068511406006546820941) (242367183349255417915733911510143839158) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 5098058974868017322350636362458053830089 := by decide +kernel
  have hInt6 : (5098058974868017322350636362458053830089 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5098058974868017322350636362458053830089 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 3239397825906986587225466854450125390625 := by decide +kernel
  have hInt9 : (3239397825906986587225466854450125390625 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3239397825906986587225466854450125390625 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5098058974868017322350636362458053830089 : Int) * 1 * (3239397825906986587225466854450125390625 : Int) = (5098058974868017322350636362458053830089 : Int) * 3239397825906986587225466854450125390625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P07LogArgument / pow2z (0 : Int)) = N3.frac (5098058974868017322350636362458053830089) (3239397825906986587225466854450125390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3239397825906986587225466854450125390625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3239397825906986587225466854450125390625 < (5098058974868017322350636362458053830089 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G031082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (131 : Int) - 131 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5098058974868017322350636362458053830089 : Int) - (Nat.log2 3239397825906986587225466854450125390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G031082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G031082P07LogDown_exact : rdn (q11EdgeS005G031082P07LogArgument / pow2z q11EdgeS005G031082P07LogK) = q11EdgeS005G031082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogArgument = N3.frac (5098058974868017322350636362458053830089) (3239397825906986587225466854450125390625) := by simp only [q11EdgeS005G031082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6478795651813973174450933708900250781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5098058974868017322350636362458053830089 : Int) * 1 * (6478795651813973174450933708900250781250 : Int) = (5098058974868017322350636362458053830089 : Int) * 3239397825906986587225466854450125390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P07LogArgument / pow2z q11EdgeS005G031082P07LogK) = N3.frac (5098058974868017322350636362458053830089) (6478795651813973174450933708900250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6478795651813973174450933708900250781250 : Nat) := by decide +kernel
  have hInt17 : (865187825515 : Int) * 6478795651813973174450933708900250781250 ≤ (5098058974868017322350636362458053830089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5098058974868017322350636362458053830089 : Int) * 1099511627776 < ((865187825515 : Int)+1) * 6478795651813973174450933708900250781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082P07LogArgument / pow2z q11EdgeS005G031082P07LogK)) = N3.frac (865187825515) 1099511627776 := root129_rdn_cert (865187825515 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P07LogDown = N3.frac (865187825515) (1099511627776) := by simp only [q11EdgeS005G031082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (865187825515 : Int) * 1099511627776 = (865187825515 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082P07LogArgument / pow2z q11EdgeS005G031082P07LogK)) = q11EdgeS005G031082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P07LogUp_exact : rup (q11EdgeS005G031082P07LogArgument / pow2z q11EdgeS005G031082P07LogK) = q11EdgeS005G031082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogArgument = N3.frac (5098058974868017322350636362458053830089) (3239397825906986587225466854450125390625) := by simp only [q11EdgeS005G031082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3239397825906986587225466854450125390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6478795651813973174450933708900250781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5098058974868017322350636362458053830089 : Int) * 1 * (6478795651813973174450933708900250781250 : Int) = (5098058974868017322350636362458053830089 : Int) * 3239397825906986587225466854450125390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P07LogArgument / pow2z q11EdgeS005G031082P07LogK) = N3.frac (5098058974868017322350636362458053830089) (6478795651813973174450933708900250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6478795651813973174450933708900250781250 : Nat) := by decide +kernel
  have hInt17 : ((865187825516 : Int)-1) * 6478795651813973174450933708900250781250 < (5098058974868017322350636362458053830089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5098058974868017322350636362458053830089 : Int) * 1099511627776 ≤ (865187825516 : Int) * 6478795651813973174450933708900250781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082P07LogArgument / pow2z q11EdgeS005G031082P07LogK)) = N3.frac (865187825516) 1099511627776 := root129_rup_cert (865187825516 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P07LogUp = N3.frac (216296956379) (274877906944) := by simp only [q11EdgeS005G031082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (865187825516 : Int) * 274877906944 = (216296956379 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082P07LogArgument / pow2z q11EdgeS005G031082P07LogK)) = q11EdgeS005G031082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P07LogY_exact : logCoordinate q11EdgeS005G031082P07LogDown = q11EdgeS005G031082P07LogY := by
  have hBridge1 : q11EdgeS005G031082P07LogDown = N3.frac (865187825515) (1099511627776) := by simp only [q11EdgeS005G031082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((865187825515 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-234323802261 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P07LogDown - (1 : Rat)) = N3.frac (-234323802261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((865187825515 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1964699453291 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P07LogDown + (1 : Rat)) = N3.frac (1964699453291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-234323802261 : Int) * 1099511627776 * (1964699453291 : Int) = (-234323802261 : Int) * 1099511627776 * (1964699453291 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P07LogDown - (1 : Rat)) / (q11EdgeS005G031082P07LogDown + (1 : Rat))) = N3.frac (-234323802261) (1964699453291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P07LogDown = ((q11EdgeS005G031082P07LogDown - (1 : Rat)) / (q11EdgeS005G031082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P07LogDown = N3.frac (-234323802261) (1964699453291) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-234323802261 : Int) * 1964699453291 = (-234323802261 : Int) * 1964699453291 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P07LogDown = q11EdgeS005G031082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P07LogH0 : Rat := ((331507990963384892658141695606159351700232642307748895621088198023928571783602135566596277285148147137575973147363324276771372 : Rat) / 329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385)
def q11EdgeS005G031082P07LogH1 : Rat := ((86210141434533067787110204026279856576266314699030204608481891592057586545478272179584747595344439041 : Rat) / 256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755)
def q11EdgeS005G031082P07LogH2 : Rat := ((4474110601947223521541920568273941274315020747109955365093643298952156879712 : Rat) / 22143051764059726374548579040795120474416436513885407072764379603118128327785)
def q11EdgeS005G031082P07LogH3 : Rat := ((165733750592767476686955661239634120177363138069511 : Rat) / 1147295320889653748742807543425031360217119353729597)
def q11EdgeS005G031082P07LogH4 : Rat := ((42954652158135967256446580 : Rat) / 382144350234433474782337419)
def q11EdgeS005G031082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P07LogP1 : Rat := ((54907644306052228712121 : Rat) / 3860043941761954290730681)
def q11EdgeS005G031082P07LogP2 : Rat := ((3014849403239949732731403405504421818292318641 : Rat) / 14899939232333165568088409654870537145676874723761)
def q11EdgeS005G031082P07LogP3 : Rat := ((165538278669412985595705652004911215068462805745981449028126390947561 : Rat) / 57514420166388899674152153352714598634847887049053005383803583384722411241)
def q11EdgeS005G031082P07LogP4 : Rat := ((9089316924216281026008138107112217992281840290421097453298136073514074134742468863876086881 : Rat) / 222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121)
def q11EdgeS005G031082P07LogP5 : Rat := ((499072980659848239707203007561890407905944313865702042760281004630051444666323649160813427491865139663923733784601 : Rat) / 856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401)
def q11EdgeS005G031082P07LogP6 : Rat := ((27402921704832230260817580939676922905464896048986262444872660447482092191023827409806776649127487124926400686405169459513041367451848721 : Rat) / 3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081)
theorem q11EdgeS005G031082P07LogH6_exact : hsum (q11EdgeS005G031082P07LogY ^ 2) 6 0 = q11EdgeS005G031082P07LogH6 := by
  have hBridge1 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge8 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P07LogH5_exact : hsum (q11EdgeS005G031082P07LogY ^ 2) 5 1 = q11EdgeS005G031082P07LogH5 := by
  have hBridge1 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge8 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54907644306052228712121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3860043941761954290730681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH6)) = q11EdgeS005G031082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 5 0 q11EdgeS005G031082P07LogH6 q11EdgeS005G031082P07LogH5 q11EdgeS005G031082P07LogH6_exact hBridge32
theorem q11EdgeS005G031082P07LogH4_exact : hsum (q11EdgeS005G031082P07LogY ^ 2) 4 2 = q11EdgeS005G031082P07LogH4 := by
  have hBridge1 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge8 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogH4 = N3.frac (42954652158135967256446580) (382144350234433474782337419) := by simp only [q11EdgeS005G031082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42460483359381497198037491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54907644306052228712121 : Int) * (1 : Int) * (42460483359381497198037491 : Int) = (54907644306052228712121 : Int) * 3860043941761954290730681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH5) = N3.frac (54907644306052228712121) (42460483359381497198037491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42460483359381497198037491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (382144350234433474782337419 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42460483359381497198037491 + (54907644306052228712121 : Int) * 9) * (382144350234433474782337419 : Int) = (42954652158135967256446580 : Int) * 9 * 42460483359381497198037491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH5)) = N3.frac (42954652158135967256446580) (382144350234433474782337419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382144350234433474782337419 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (382144350234433474782337419 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42954652158135967256446580 : Int) * 382144350234433474782337419 = (42954652158135967256446580 : Int) * 382144350234433474782337419 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH5)) = q11EdgeS005G031082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 4 1 q11EdgeS005G031082P07LogH5 q11EdgeS005G031082P07LogH4 q11EdgeS005G031082P07LogH5_exact hBridge32
theorem q11EdgeS005G031082P07LogH3_exact : hsum (q11EdgeS005G031082P07LogY ^ 2) 3 3 = q11EdgeS005G031082P07LogH3 := by
  have hBridge1 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge8 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogH3 = N3.frac (165733750592767476686955661239634120177363138069511) (1147295320889653748742807543425031360217119353729597) := by simp only [q11EdgeS005G031082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P07LogH4 = N3.frac (42954652158135967256446580) (382144350234433474782337419) := by simp only [q11EdgeS005G031082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (382144350234433474782337419 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (163899331555664821248972506203575908602445621961371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54907644306052228712121 : Int) * (42954652158135967256446580 : Int) * (163899331555664821248972506203575908602445621961371 : Int) = (262059862443236491140450719436887367845359444020 : Int) * 3860043941761954290730681 * 382144350234433474782337419 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH4) = N3.frac (262059862443236491140450719436887367845359444020) (163899331555664821248972506203575908602445621961371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (163899331555664821248972506203575908602445621961371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1147295320889653748742807543425031360217119353729597 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 163899331555664821248972506203575908602445621961371 + (262059862443236491140450719436887367845359444020 : Int) * 7) * (1147295320889653748742807543425031360217119353729597 : Int) = (165733750592767476686955661239634120177363138069511 : Int) * 7 * 163899331555664821248972506203575908602445621961371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH4)) = N3.frac (165733750592767476686955661239634120177363138069511) (1147295320889653748742807543425031360217119353729597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1147295320889653748742807543425031360217119353729597 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1147295320889653748742807543425031360217119353729597 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165733750592767476686955661239634120177363138069511 : Int) * 1147295320889653748742807543425031360217119353729597 = (165733750592767476686955661239634120177363138069511 : Int) * 1147295320889653748742807543425031360217119353729597 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH4)) = q11EdgeS005G031082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 3 2 q11EdgeS005G031082P07LogH4 q11EdgeS005G031082P07LogH3 q11EdgeS005G031082P07LogH4_exact hBridge32
theorem q11EdgeS005G031082P07LogH2_exact : hsum (q11EdgeS005G031082P07LogY ^ 2) 2 4 = q11EdgeS005G031082P07LogH2 := by
  have hBridge1 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge8 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogH2 = N3.frac (4474110601947223521541920568273941274315020747109955365093643298952156879712) (22143051764059726374548579040795120474416436513885407072764379603118128327785) := by simp only [q11EdgeS005G031082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P07LogH3 = N3.frac (165733750592767476686955661239634120177363138069511) (1147295320889653748742807543425031360217119353729597) := by simp only [q11EdgeS005G031082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1147295320889653748742807543425031360217119353729597 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4428610352811945274909715808159024094883287302777081414552875920623625665557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54907644306052228712121 : Int) * (165733750592767476686955661239634120177363138069511 : Int) * (4428610352811945274909715808159024094883287302777081414552875920623625665557 : Int) = (9100049827055649326440952022983435886346688866574790108153475665706242831 : Int) * 3860043941761954290730681 * 1147295320889653748742807543425031360217119353729597 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH3) = N3.frac (9100049827055649326440952022983435886346688866574790108153475665706242831) (4428610352811945274909715808159024094883287302777081414552875920623625665557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4428610352811945274909715808159024094883287302777081414552875920623625665557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22143051764059726374548579040795120474416436513885407072764379603118128327785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4428610352811945274909715808159024094883287302777081414552875920623625665557 + (9100049827055649326440952022983435886346688866574790108153475665706242831 : Int) * 5) * (22143051764059726374548579040795120474416436513885407072764379603118128327785 : Int) = (4474110601947223521541920568273941274315020747109955365093643298952156879712 : Int) * 5 * 4428610352811945274909715808159024094883287302777081414552875920623625665557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH3)) = N3.frac (4474110601947223521541920568273941274315020747109955365093643298952156879712) (22143051764059726374548579040795120474416436513885407072764379603118128327785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22143051764059726374548579040795120474416436513885407072764379603118128327785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22143051764059726374548579040795120474416436513885407072764379603118128327785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4474110601947223521541920568273941274315020747109955365093643298952156879712 : Int) * 22143051764059726374548579040795120474416436513885407072764379603118128327785 = (4474110601947223521541920568273941274315020747109955365093643298952156879712 : Int) * 22143051764059726374548579040795120474416436513885407072764379603118128327785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH3)) = q11EdgeS005G031082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 2 3 q11EdgeS005G031082P07LogH3 q11EdgeS005G031082P07LogH2 q11EdgeS005G031082P07LogH3_exact hBridge32
theorem q11EdgeS005G031082P07LogH1_exact : hsum (q11EdgeS005G031082P07LogY ^ 2) 1 5 = q11EdgeS005G031082P07LogH1 := by
  have hBridge1 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge8 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogH1 = N3.frac (86210141434533067787110204026279856576266314699030204608481891592057586545478272179584747595344439041) (256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755) := by simp only [q11EdgeS005G031082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P07LogH2 = N3.frac (4474110601947223521541920568273941274315020747109955365093643298952156879712) (22143051764059726374548579040795120474416436513885407072764379603118128327785) := by simp only [q11EdgeS005G031082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22143051764059726374548579040795120474416436513885407072764379603118128327785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (85473152813980101655691022669909158150255668614890186411177396343531580282045856109597264072324271585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54907644306052228712121 : Int) * (4474110601947223521541920568273941274315020747109955365093643298952156879712 : Int) * (85473152813980101655691022669909158150255668614890186411177396343531580282045856109597264072324271585 : Int) = (245662873517655377139727118790232808670215361380006065768165082842002087810805356662494507673389152 : Int) * 3860043941761954290730681 * 22143051764059726374548579040795120474416436513885407072764379603118128327785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH2) = N3.frac (245662873517655377139727118790232808670215361380006065768165082842002087810805356662494507673389152) (85473152813980101655691022669909158150255668614890186411177396343531580282045856109597264072324271585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85473152813980101655691022669909158150255668614890186411177396343531580282045856109597264072324271585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 85473152813980101655691022669909158150255668614890186411177396343531580282045856109597264072324271585 + (245662873517655377139727118790232808670215361380006065768165082842002087810805356662494507673389152 : Int) * 3) * (256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755 : Int) = (86210141434533067787110204026279856576266314699030204608481891592057586545478272179584747595344439041 : Int) * 3 * 85473152813980101655691022669909158150255668614890186411177396343531580282045856109597264072324271585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH2)) = N3.frac (86210141434533067787110204026279856576266314699030204608481891592057586545478272179584747595344439041) (256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (86210141434533067787110204026279856576266314699030204608481891592057586545478272179584747595344439041 : Int) * 256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755 = (86210141434533067787110204026279856576266314699030204608481891592057586545478272179584747595344439041 : Int) * 256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH2)) = q11EdgeS005G031082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 1 4 q11EdgeS005G031082P07LogH2 q11EdgeS005G031082P07LogH1 q11EdgeS005G031082P07LogH2_exact hBridge32
theorem q11EdgeS005G031082P07LogH0_exact : hsum (q11EdgeS005G031082P07LogY ^ 2) 0 6 = q11EdgeS005G031082P07LogH0 := by
  have hBridge1 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge8 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P07LogH0 = N3.frac (331507990963384892658141695606159351700232642307748895621088198023928571783602135566596277285148147137575973147363324276771372) (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385) := by simp only [q11EdgeS005G031082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P07LogH1 = N3.frac (86210141434533067787110204026279856576266314699030204608481891592057586545478272179584747595344439041) (256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755) := by simp only [q11EdgeS005G031082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54907644306052228712121 : Int) * (86210141434533067787110204026279856576266314699030204608481891592057586545478272179584747595344439041 : Int) * (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 : Int) = (1577865260487265638636176178621190466220971971590504299941456977831043381646245122515277501099963098471269147417503540771987 : Int) * 3860043941761954290730681 * 256419458441940304967073068009727474450767005844670559233532189030594740846137568328791792216972814755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH1) = N3.frac (1577865260487265638636176178621190466220971971590504299941456977831043381646245122515277501099963098471269147417503540771987) (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 + (1577865260487265638636176178621190466220971971590504299941456977831043381646245122515277501099963098471269147417503540771987 : Int) * 1) * (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 : Int) = (331507990963384892658141695606159351700232642307748895621088198023928571783602135566596277285148147137575973147363324276771372 : Int) * 1 * 329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH1)) = N3.frac (331507990963384892658141695606159351700232642307748895621088198023928571783602135566596277285148147137575973147363324276771372) (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (331507990963384892658141695606159351700232642307748895621088198023928571783602135566596277285148147137575973147363324276771372 : Int) * 329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 = (331507990963384892658141695606159351700232642307748895621088198023928571783602135566596277285148147137575973147363324276771372 : Int) * 329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P07LogY ^ 2) * q11EdgeS005G031082P07LogH1)) = q11EdgeS005G031082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 0 5 q11EdgeS005G031082P07LogH1 q11EdgeS005G031082P07LogH0 q11EdgeS005G031082P07LogH1_exact hBridge32
theorem q11EdgeS005G031082P07LogP0_exact : (q11EdgeS005G031082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P07LogP0 := by
  have hBridge1 : q11EdgeS005G031082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P07LogP1_exact : (q11EdgeS005G031082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P07LogP1 := by
  have hBridge1 : q11EdgeS005G031082P07LogP1 = N3.frac (54907644306052228712121) (3860043941761954290730681) := by simp only [q11EdgeS005G031082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge10 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (54907644306052228712121 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1 * 3860043941761954290730681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P07LogP0 * (q11EdgeS005G031082P07LogY ^ 2)) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54907644306052228712121 : Int) * 3860043941761954290730681 = (54907644306052228712121 : Int) * 3860043941761954290730681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P07LogP0 * (q11EdgeS005G031082P07LogY ^ 2)) = q11EdgeS005G031082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 0 q11EdgeS005G031082P07LogP0 q11EdgeS005G031082P07LogP1 q11EdgeS005G031082P07LogP0_exact hBridge19
theorem q11EdgeS005G031082P07LogP2_exact : (q11EdgeS005G031082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P07LogP2 := by
  have hBridge1 : q11EdgeS005G031082P07LogP2 = N3.frac (3014849403239949732731403405504421818292318641) (14899939232333165568088409654870537145676874723761) := by simp only [q11EdgeS005G031082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P07LogP1 = N3.frac (54907644306052228712121) (3860043941761954290730681) := by simp only [q11EdgeS005G031082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge10 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge9.trans hBridge8
  have hInt11 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14899939232333165568088409654870537145676874723761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54907644306052228712121 : Int) * (54907644306052228712121 : Int) * (14899939232333165568088409654870537145676874723761 : Int) = (3014849403239949732731403405504421818292318641 : Int) * 3860043941761954290730681 * 3860043941761954290730681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P07LogP1 * (q11EdgeS005G031082P07LogY ^ 2)) = N3.frac (3014849403239949732731403405504421818292318641) (14899939232333165568088409654870537145676874723761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14899939232333165568088409654870537145676874723761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14899939232333165568088409654870537145676874723761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3014849403239949732731403405504421818292318641 : Int) * 14899939232333165568088409654870537145676874723761 = (3014849403239949732731403405504421818292318641 : Int) * 14899939232333165568088409654870537145676874723761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P07LogP1 * (q11EdgeS005G031082P07LogY ^ 2)) = q11EdgeS005G031082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 1 q11EdgeS005G031082P07LogP1 q11EdgeS005G031082P07LogP2 q11EdgeS005G031082P07LogP1_exact hBridge19
theorem q11EdgeS005G031082P07LogP3_exact : (q11EdgeS005G031082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P07LogP3 := by
  have hBridge1 : q11EdgeS005G031082P07LogP3 = N3.frac (165538278669412985595705652004911215068462805745981449028126390947561) (57514420166388899674152153352714598634847887049053005383803583384722411241) := by simp only [q11EdgeS005G031082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P07LogP2 = N3.frac (3014849403239949732731403405504421818292318641) (14899939232333165568088409654870537145676874723761) := by simp only [q11EdgeS005G031082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge10 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge9.trans hBridge8
  have hInt11 : (14899939232333165568088409654870537145676874723761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (57514420166388899674152153352714598634847887049053005383803583384722411241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3014849403239949732731403405504421818292318641 : Int) * (54907644306052228712121 : Int) * (57514420166388899674152153352714598634847887049053005383803583384722411241 : Int) = (165538278669412985595705652004911215068462805745981449028126390947561 : Int) * 14899939232333165568088409654870537145676874723761 * 3860043941761954290730681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P07LogP2 * (q11EdgeS005G031082P07LogY ^ 2)) = N3.frac (165538278669412985595705652004911215068462805745981449028126390947561) (57514420166388899674152153352714598634847887049053005383803583384722411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57514420166388899674152153352714598634847887049053005383803583384722411241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57514420166388899674152153352714598634847887049053005383803583384722411241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (165538278669412985595705652004911215068462805745981449028126390947561 : Int) * 57514420166388899674152153352714598634847887049053005383803583384722411241 = (165538278669412985595705652004911215068462805745981449028126390947561 : Int) * 57514420166388899674152153352714598634847887049053005383803583384722411241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P07LogP2 * (q11EdgeS005G031082P07LogY ^ 2)) = q11EdgeS005G031082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 2 q11EdgeS005G031082P07LogP2 q11EdgeS005G031082P07LogP3 q11EdgeS005G031082P07LogP2_exact hBridge19
theorem q11EdgeS005G031082P07LogP4_exact : (q11EdgeS005G031082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P07LogP4 := by
  have hBridge1 : q11EdgeS005G031082P07LogP4 = N3.frac (9089316924216281026008138107112217992281840290421097453298136073514074134742468863876086881) (222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121) := by simp only [q11EdgeS005G031082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P07LogP3 = N3.frac (165538278669412985595705652004911215068462805745981449028126390947561) (57514420166388899674152153352714598634847887049053005383803583384722411241) := by simp only [q11EdgeS005G031082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge10 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge9.trans hBridge8
  have hInt11 : (57514420166388899674152153352714598634847887049053005383803583384722411241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (165538278669412985595705652004911215068462805745981449028126390947561 : Int) * (54907644306052228712121 : Int) * (222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121 : Int) = (9089316924216281026008138107112217992281840290421097453298136073514074134742468863876086881 : Int) * 57514420166388899674152153352714598634847887049053005383803583384722411241 * 3860043941761954290730681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P07LogP3 * (q11EdgeS005G031082P07LogY ^ 2)) = N3.frac (9089316924216281026008138107112217992281840290421097453298136073514074134742468863876086881) (222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9089316924216281026008138107112217992281840290421097453298136073514074134742468863876086881 : Int) * 222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121 = (9089316924216281026008138107112217992281840290421097453298136073514074134742468863876086881 : Int) * 222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P07LogP3 * (q11EdgeS005G031082P07LogY ^ 2)) = q11EdgeS005G031082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 3 q11EdgeS005G031082P07LogP3 q11EdgeS005G031082P07LogP4 q11EdgeS005G031082P07LogP3_exact hBridge19
theorem q11EdgeS005G031082P07LogP5_exact : (q11EdgeS005G031082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P07LogP5 := by
  have hBridge1 : q11EdgeS005G031082P07LogP5 = N3.frac (499072980659848239707203007561890407905944313865702042760281004630051444666323649160813427491865139663923733784601) (856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401) := by simp only [q11EdgeS005G031082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P07LogP4 = N3.frac (9089316924216281026008138107112217992281840290421097453298136073514074134742468863876086881) (222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121) := by simp only [q11EdgeS005G031082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge10 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge9.trans hBridge8
  have hInt11 : (222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9089316924216281026008138107112217992281840290421097453298136073514074134742468863876086881 : Int) * (54907644306052228712121 : Int) * (856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401 : Int) = (499072980659848239707203007561890407905944313865702042760281004630051444666323649160813427491865139663923733784601 : Int) * 222008189127221043261535123817945865325339398999714769899162068424757351381937288596356530057985121 * 3860043941761954290730681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P07LogP4 * (q11EdgeS005G031082P07LogY ^ 2)) = N3.frac (499072980659848239707203007561890407905944313865702042760281004630051444666323649160813427491865139663923733784601) (856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (499072980659848239707203007561890407905944313865702042760281004630051444666323649160813427491865139663923733784601 : Int) * 856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401 = (499072980659848239707203007561890407905944313865702042760281004630051444666323649160813427491865139663923733784601 : Int) * 856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P07LogP4 * (q11EdgeS005G031082P07LogY ^ 2)) = q11EdgeS005G031082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 4 q11EdgeS005G031082P07LogP4 q11EdgeS005G031082P07LogP5 q11EdgeS005G031082P07LogP4_exact hBridge19
theorem q11EdgeS005G031082P07LogP6_exact : (q11EdgeS005G031082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P07LogP6 := by
  have hBridge1 : q11EdgeS005G031082P07LogP6 = N3.frac (27402921704832230260817580939676922905464896048986262444872660447482092191023827409806776649127487124926400686405169459513041367451848721) (3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081) := by simp only [q11EdgeS005G031082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P07LogP5 = N3.frac (499072980659848239707203007561890407905944313865702042760281004630051444666323649160813427491865139663923733784601) (856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401) := by simp only [q11EdgeS005G031082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge10 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge9.trans hBridge8
  have hInt11 : (856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (499072980659848239707203007561890407905944313865702042760281004630051444666323649160813427491865139663923733784601 : Int) * (54907644306052228712121 : Int) * (3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081 : Int) = (27402921704832230260817580939676922905464896048986262444872660447482092191023827409806776649127487124926400686405169459513041367451848721 : Int) * 856961365462071758492222128383216003205225117756255561873108418301552021823262053101509090348177101400271958441417716197401 * 3860043941761954290730681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P07LogP5 * (q11EdgeS005G031082P07LogY ^ 2)) = N3.frac (27402921704832230260817580939676922905464896048986262444872660447482092191023827409806776649127487124926400686405169459513041367451848721) (3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27402921704832230260817580939676922905464896048986262444872660447482092191023827409806776649127487124926400686405169459513041367451848721 : Int) * 3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081 = (27402921704832230260817580939676922905464896048986262444872660447482092191023827409806776649127487124926400686405169459513041367451848721 : Int) * 3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P07LogP5 * (q11EdgeS005G031082P07LogY ^ 2)) = q11EdgeS005G031082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07LogY ^ 2) 5 q11EdgeS005G031082P07LogP5 q11EdgeS005G031082P07LogP6 q11EdgeS005G031082P07LogP5_exact hBridge19
def q11EdgeS005G031082P07LogPositive : QI := ⟨((124649549059 : Rat) / 274877906944), ((498598196243 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082P07LogPositive_exact : logPos q11EdgeS005G031082P07LogArgument q11EdgeS005G031082P07LogK = q11EdgeS005G031082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P07LogArgument q11EdgeS005G031082P07LogK q11EdgeS005G031082P07LogDown q11EdgeS005G031082P07LogUp q11EdgeS005G031082P07LogY q11EdgeS005G031082P07LogH0 q11EdgeS005G031082P07LogP6 q11EdgeS005G031082P07LogPositive
    q11EdgeS005G031082P07LogDown_exact q11EdgeS005G031082P07LogUp_exact q11EdgeS005G031082P07LogY_exact q11EdgeS005G031082P07LogH0_exact q11EdgeS005G031082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P07LogDown = N3.frac (865187825515) (1099511627776) := by simp only [q11EdgeS005G031082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P07LogUp = N3.frac (216296956379) (274877906944) := by simp only [q11EdgeS005G031082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P07LogY = N3.frac (-234323802261) (1964699453291) := by simp only [q11EdgeS005G031082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P07LogH0 = N3.frac (331507990963384892658141695606159351700232642307748895621088198023928571783602135566596277285148147137575973147363324276771372) (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385) := by simp only [q11EdgeS005G031082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P07LogP6 = N3.frac (27402921704832230260817580939676922905464896048986262444872660447482092191023827409806776649127487124926400686405169459513041367451848721) (3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081) := by simp only [q11EdgeS005G031082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (865187825515 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1964699453291 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-234323802261 : Int) * 1 < (0 : Int) * 1964699453291 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G031082P07LogY) = N3.frac (234323802261) (1964699453291) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-234323802261) (1964699453291))
  have hInt18 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-234323802261 : Int) * (331507990963384892658141695606159351700232642307748895621088198023928571783602135566596277285148147137575973147363324276771372 : Int) * (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 : Int) = (-77680212922445576478461105352936936461461267823818494925556999695399849601008930896804421275383780341955885494647409411353795808033672092 : Int) * 1964699453291 * 329930125702897627019505519427538161234011670336158391321146741046097528401955890444080999784048184039104703999945820735999385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0) = N3.frac (-77680212922445576478461105352936936461461267823818494925556999695399849601008930896804421275383780341955885494647409411353795808033672092) (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-77680212922445576478461105352936936461461267823818494925556999695399849601008930896804421275383780341955885494647409411353795808033672092 : Int) * (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 : Int) = (-155360425844891152956922210705873872922922535647636989851113999390799699202017861793608842550767560683911770989294818822707591616067344184 : Int) * 1 * 648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) = N3.frac (-155360425844891152956922210705873872922922535647636989851113999390799699202017861793608842550767560683911770989294818822707591616067344184) (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6499046074682701311251810051994782204318367518460141399080405647342003503147901300150307065364048641767159297655527973298679129946810962326915059533706975276571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (234323802261 : Int) * (27402921704832230260817580939676922905464896048986262444872660447482092191023827409806776649127487124926400686405169459513041367451848721 : Int) * (6499046074682701311251810051994782204318367518460141399080405647342003503147901300150307065364048641767159297655527973298679129946810962326915059533706975276571 : Int) = (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181 : Int) * 1964699453291 * 3307908527075922146079366118439941696187943349964097477783973954873833357900169269809104898167648197742117288670396877387227347401886717089123160081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) = N3.frac (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181) (6499046074682701311251810051994782204318367518460141399080405647342003503147901300150307065364048641767159297655527973298679129946810962326915059533706975276571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1964699453291 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-234323802261 : Int) * (-234323802261 : Int) * (3860043941761954290730681 : Int) = (54907644306052228712121 : Int) * 1964699453291 * 1964699453291 := by decide +kernel
  have hBridge37 : (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) = N3.frac (54907644306052228712121) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G031082P07LogY ^ 2) = (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogY) := pow_two q11EdgeS005G031082P07LogY
  have hBridge39 : (q11EdgeS005G031082P07LogY ^ 2) = N3.frac (54907644306052228712121) (3860043941761954290730681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3860043941761954290730681 - (54907644306052228712121 : Int) * 1) * (3860043941761954290730681 : Int) = (3805136297455902062018560 : Int) * 1 * 3860043941761954290730681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2)) = N3.frac (3805136297455902062018560) (3860043941761954290730681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6499046074682701311251810051994782204318367518460141399080405647342003503147901300150307065364048641767159297655527973298679129946810962326915059533706975276571 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3860043941761954290730681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6406599637393068718268757914813341149537514620473022769082721727339961705984321393744849427051827135709835241762343249804697884106196366610739324221184236584960 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3805136297455902062018560 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181 : Int) * 3860043941761954290730681 * (6406599637393068718268757914813341149537514620473022769082721727339961705984321393744849427051827135709835241762343249804697884106196366610739324221184236584960 : Int) = (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181 : Int) * 6499046074682701311251810051994782204318367518460141399080405647342003503147901300150307065364048641767159297655527973298679129946810962326915059533706975276571 * (3805136297455902062018560 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))) = N3.frac (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181) (6406599637393068718268757914813341149537514620473022769082721727339961705984321393744849427051827135709835241762343249804697884106196366610739324221184236584960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6406599637393068718268757914813341149537514620473022769082721727339961705984321393744849427051827135709835241762343249804697884106196366610739324221184236584960 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181 : Int) * (3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480 : Int) = (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181 : Int) * 1 * 6406599637393068718268757914813341149537514620473022769082721727339961705984321393744849427051827135709835241762343249804697884106196366610739324221184236584960 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2)))) = N3.frac (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181) (3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G031082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G031082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G031082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((216296956379 : Int) * 1099511627776 - (865187825515 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G031082P07LogUp - q11EdgeS005G031082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (865187825515 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (865187825515 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (865187825515 : Int) = (1 : Int) * 1099511627776 * (865187825515 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P07LogUp - q11EdgeS005G031082P07LogDown) / q11EdgeS005G031082P07LogDown) = N3.frac (1) (865187825515) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-155360425844891152956922210705873872922922535647636989851113999390799699202017861793608842550767560683911770989294818822707591616067344184 : Int) * 3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480 - (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181 : Int) * 648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035) * (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) = (-59116759557554564737067235451419996605133681186642360789327603071957501075026511202741266005110896693040638938602069561804529286400738524516658912442015442985441 : Int) * 648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 * 3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) = N3.frac (-59116759557554564737067235451419996605133681186642360789327603071957501075026511202741266005110896693040638938602069561804529286400738524516658912442015442985441) (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G031082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-59116759557554564737067235451419996605133681186642360789327603071957501075026511202741266005110896693040638938602069561804529286400738524516658912442015442985441 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960) * (23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 : Int) = (10666925883713466351843771133489713942146995254353280128486213454115225068829282165993380037334132567992756401210438715729798857047453446221992965902279259521052861792644673007 : Int) * 246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) + ((q11EdgeS005G031082P07LogK : Rat) * L2.lo)) = N3.frac (10666925883713466351843771133489713942146995254353280128486213454115225068829282165993380037334132567992756401210438715729798857047453446221992965902279259521052861792644673007) (23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-155360425844891152956922210705873872922922535647636989851113999390799699202017861793608842550767560683911770989294818822707591616067344184 : Int) * 3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480 + (6421156806936772531815439292301217852125097898059577130637791700020789545908039573114954943747941471241077318619659599359130150737500041138489758181 : Int) * 648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035) * (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) = (-59116759556565706588798972481520418954119293637415095713026428193839281153223309612671427910851193631703455952030943654737101708099432481303083906106688020225567 : Int) * 648213537592713874899763723812441204666502138624164113617839041340454163480389082850583031482640156244430364113799934893638282952012226035 * 3203299818696534359134378957406670574768757310236511384541360863669980852992160696872424713525913567854917620881171624902348942053098183305369662110592118292480 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) = N3.frac (-59116759556565706588798972481520418954119293637415095713026428193839281153223309612671427910851193631703455952030943654737101708099432481303083906106688020225567) (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (865187825515 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-59116759556565706588798972481520418954119293637415095713026428193839281153223309612671427910851193631703455952030943654737101708099432481303083906106688020225567 : Int) * 865187825515 + (1 : Int) * 246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960) * (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) = (-59116759556280619260052970801077035097796568628829831659562892239578755388128987166956452305275647921649007018879593014504843891251549661336877252849729581686303 : Int) * 246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 * 865187825515 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) + ((q11EdgeS005G031082P07LogUp - q11EdgeS005G031082P07LogDown) / q11EdgeS005G031082P07LogDown)) = N3.frac (-59116759556280619260052970801077035097796568628829831659562892239578755388128987166956452305275647921649007018879593014504843891251549661336877252849729581686303) (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G031082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-59116759556280619260052970801077035097796568628829831659562892239578755388128987166956452305275647921649007018879593014504843891251549661336877252849729581686303 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960) * (23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 : Int) = (10666925883834959260060335191448564292812131566602734890374899171246549556849912890164770783023109346504834555074724365222493144534201100020788907076822108242905303960166683153 : Int) * 246654086039633145653347179720313634257194312888211376609684786502588525680396373659176702941495344724828656807850215117480868538088560114513463982515593108520960 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) + ((q11EdgeS005G031082P07LogUp - q11EdgeS005G031082P07LogDown) / q11EdgeS005G031082P07LogDown)) + ((q11EdgeS005G031082P07LogK : Rat) * L2.hi)) = N3.frac (10666925883834959260060335191448564292812131566602734890374899171246549556849912890164770783023109346504834555074724365222493144534201100020788907076822108242905303960166683153) (23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (498598196236 : Int) * 23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 ≤ (10666925883713466351843771133489713942146995254353280128486213454115225068829282165993380037334132567992756401210438715729798857047453446221992965902279259521052861792644673007 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (10666925883713466351843771133489713942146995254353280128486213454115225068829282165993380037334132567992756401210438715729798857047453446221992965902279259521052861792644673007 : Int) * 1099511627776 < ((498598196236 : Int)+1) * 23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) + ((q11EdgeS005G031082P07LogK : Rat) * L2.lo))) = N3.frac (498598196236) 1099511627776 := root129_rdn_cert (498598196236 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((498598196243 : Int)-1) * 23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 < (10666925883834959260060335191448564292812131566602734890374899171246549556849912890164770783023109346504834555074724365222493144534201100020788907076822108242905303960166683153 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (10666925883834959260060335191448564292812131566602734890374899171246549556849912890164770783023109346504834555074724365222493144534201100020788907076822108242905303960166683153 : Int) * 1099511627776 ≤ (498598196243 : Int) * 23522766689265551152548521015197146821708136833974015866249540949114658897437703481595678609990629646761766129288693916080557683762413035823198698283728896000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) + ((q11EdgeS005G031082P07LogUp - q11EdgeS005G031082P07LogDown) / q11EdgeS005G031082P07LogDown)) + ((q11EdgeS005G031082P07LogK : Rat) * L2.hi))) = N3.frac (498598196243) 1099511627776 := root129_rup_cert (498598196243 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G031082P07LogPositive.lo = N3.frac (124649549059) (274877906944) := by simp only [q11EdgeS005G031082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G031082P07LogPositive.hi = N3.frac (498598196243) (1099511627776) := by simp only [q11EdgeS005G031082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (498598196236 : Int) * 274877906944 = (124649549059 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) + ((q11EdgeS005G031082P07LogK : Rat) * L2.lo))) = q11EdgeS005G031082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (498598196243 : Int) * 1099511627776 = (498598196243 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G031082P07LogY * q11EdgeS005G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P07LogY) * q11EdgeS005G031082P07LogP6) / ((1 : Rat) - (q11EdgeS005G031082P07LogY ^ 2))))) + ((q11EdgeS005G031082P07LogUp - q11EdgeS005G031082P07LogDown) / q11EdgeS005G031082P07LogDown)) + ((q11EdgeS005G031082P07LogK : Rat) * L2.hi))) = q11EdgeS005G031082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G031082P07LogValue : QI := ⟨((124649549059 : Rat) / 274877906944), ((498598196243 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082P07LogValue_exact : logI q11EdgeS005G031082P07LogArgument = q11EdgeS005G031082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P07LogArgument q11EdgeS005G031082P07LogK q11EdgeS005G031082P07LogPositive q11EdgeS005G031082P07LogValue q11EdgeS005G031082P07LogK_exact q11EdgeS005G031082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P07LogArgument = N3.frac (5098058974868017322350636362458053830089) (3239397825906986587225466854450125390625) := by simp only [q11EdgeS005G031082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3239397825906986587225466854450125390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3239397825906986587225466854450125390625 < (5098058974868017322350636362458053830089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P07LogPositive.lo = N3.frac (124649549059) (274877906944) := by simp only [q11EdgeS005G031082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P07LogPositive.hi = N3.frac (498598196243) (1099511627776) := by simp only [q11EdgeS005G031082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P07LogValue.lo = N3.frac (124649549059) (274877906944) := by simp only [q11EdgeS005G031082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P07LogValue.hi = N3.frac (498598196243) (1099511627776) := by simp only [q11EdgeS005G031082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (124649549059 : Int) * 274877906944 = (124649549059 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P07LogPositive.lo = q11EdgeS005G031082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (498598196243 : Int) * 1099511627776 = (498598196243 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P07LogPositive.hi = q11EdgeS005G031082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P07AtanMagnitude : Rat := ((66337211721048281533 : Rat) / 26408962795703125000)
def q11EdgeS005G031082P07AtanReduced : Rat := ((26408962795703125000 : Rat) / 66337211721048281533)
def q11EdgeS005G031082P07AtanRatio : Rat := ((-13519286129642031533 : Rat) / 159083386237799688066)
def q11EdgeS005G031082P07AtanDown : Rat := ((-1459986317 : Rat) / 17179869184)
def q11EdgeS005G031082P07AtanUp : Rat := ((-93439124287 : Rat) / 1099511627776)
def q11EdgeS005G031082P07AtanIndex : Nat := 2
theorem q11EdgeS005G031082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P07AtanArgument = q11EdgeS005G031082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P07AtanArgument = N3.frac (-66337211721048281533) (26408962795703125000) := by simp only [q11EdgeS005G031082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (26408962795703125000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-66337211721048281533 : Int) * 1 < (0 : Int) * 26408962795703125000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P07AtanArgument) = N3.frac (66337211721048281533) (26408962795703125000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-66337211721048281533) (26408962795703125000))
  have hBridge8 : q11EdgeS005G031082P07AtanMagnitude = N3.frac (66337211721048281533) (26408962795703125000) := by simp only [q11EdgeS005G031082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (26408962795703125000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26408962795703125000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (66337211721048281533 : Int) * 26408962795703125000 = (66337211721048281533 : Int) * 26408962795703125000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P07AtanArgument) = q11EdgeS005G031082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P07AtanMagnitude = q11EdgeS005G031082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P07AtanMagnitude = N3.frac (66337211721048281533) (26408962795703125000) := by simp only [q11EdgeS005G031082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26408962795703125000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 26408962795703125000 < (66337211721048281533 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (26408962795703125000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 26408962795703125000 * (66337211721048281533 : Int) = (26408962795703125000 : Int) * 1 * (66337211721048281533 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082P07AtanMagnitude) = N3.frac (26408962795703125000) (66337211721048281533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082P07AtanReduced = N3.frac (26408962795703125000) (66337211721048281533) := by simp only [q11EdgeS005G031082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (26408962795703125000 : Int) * 66337211721048281533 = (26408962795703125000 : Int) * 66337211721048281533 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082P07AtanMagnitude) = q11EdgeS005G031082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082P07AtanIndex_exact : atIdx q11EdgeS005G031082P07AtanReduced = q11EdgeS005G031082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P07AtanReduced = N3.frac (26408962795703125000) (66337211721048281533) := by simp only [q11EdgeS005G031082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (66337211721048281533 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 66337211721048281533 ≤ (26408962795703125000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (66337211721048281533 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 66337211721048281533 ≤ (26408962795703125000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (66337211721048281533 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (26408962795703125000 : Int) * 8 < (5 : Int) * 66337211721048281533 := by decide +kernel
  have hBridge37 : q11EdgeS005G031082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G031082P07AtanIndex]
theorem q11EdgeS005G031082P07AtanRatio_exact : (q11EdgeS005G031082P07AtanReduced - (q11EdgeS005G031082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P07AtanReduced * ((q11EdgeS005G031082P07AtanIndex : Rat) / 4)) = q11EdgeS005G031082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P07AtanReduced = N3.frac (26408962795703125000) (66337211721048281533) := by simp only [q11EdgeS005G031082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G031082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G031082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132674423442096563066 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((26408962795703125000 : Int) * 2 - (1 : Int) * 66337211721048281533) * (132674423442096563066 : Int) = (-13519286129642031533 : Int) * 66337211721048281533 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P07AtanReduced - ((q11EdgeS005G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13519286129642031533) (132674423442096563066) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26408962795703125000 : Int) * (1 : Int) * (66337211721048281533 : Int) = (13204481397851562500 : Int) * 66337211721048281533 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P07AtanReduced * ((q11EdgeS005G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (13204481397851562500) (66337211721048281533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 66337211721048281533 + (13204481397851562500 : Int) * 1) * (66337211721048281533 : Int) = (79541693118899844033 : Int) * 1 * 66337211721048281533 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P07AtanReduced * ((q11EdgeS005G031082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (79541693118899844033) (66337211721048281533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (132674423442096563066 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (66337211721048281533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159083386237799688066 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (79541693118899844033 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-13519286129642031533 : Int) * 66337211721048281533 * (159083386237799688066 : Int) = (-13519286129642031533 : Int) * 132674423442096563066 * (79541693118899844033 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P07AtanReduced - ((q11EdgeS005G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P07AtanReduced * ((q11EdgeS005G031082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-13519286129642031533) (159083386237799688066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P07AtanRatio = N3.frac (-13519286129642031533) (159083386237799688066) := by simp only [q11EdgeS005G031082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (159083386237799688066 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (159083386237799688066 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-13519286129642031533 : Int) * 159083386237799688066 = (-13519286129642031533 : Int) * 159083386237799688066 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P07AtanReduced - ((q11EdgeS005G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P07AtanReduced * ((q11EdgeS005G031082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P07AtanDown_exact : rdn q11EdgeS005G031082P07AtanRatio = q11EdgeS005G031082P07AtanDown := by
  have hBridge1 : q11EdgeS005G031082P07AtanRatio = N3.frac (-13519286129642031533) (159083386237799688066) := by simp only [q11EdgeS005G031082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159083386237799688066 : Nat) := by decide +kernel
  have hInt3 : (-93439124288 : Int) * 159083386237799688066 ≤ (-13519286129642031533 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-13519286129642031533 : Int) * 1099511627776 < ((-93439124288 : Int)+1) * 159083386237799688066 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P07AtanRatio) = N3.frac (-93439124288) 1099511627776 := root129_rdn_cert (-93439124288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-93439124288 : Int) * 17179869184 = (-1459986317 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P07AtanRatio) = q11EdgeS005G031082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P07AtanUp_exact : rup q11EdgeS005G031082P07AtanRatio = q11EdgeS005G031082P07AtanUp := by
  have hBridge1 : q11EdgeS005G031082P07AtanRatio = N3.frac (-13519286129642031533) (159083386237799688066) := by simp only [q11EdgeS005G031082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159083386237799688066 : Nat) := by decide +kernel
  have hInt3 : ((-93439124287 : Int)-1) * 159083386237799688066 < (-13519286129642031533 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-13519286129642031533 : Int) * 1099511627776 ≤ (-93439124287 : Int) * 159083386237799688066 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P07AtanRatio) = N3.frac (-93439124287) 1099511627776 := root129_rup_cert (-93439124287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P07AtanUp = N3.frac (-93439124287) (1099511627776) := by simp only [q11EdgeS005G031082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-93439124287 : Int) * 1099511627776 = (-93439124287 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P07AtanRatio) = q11EdgeS005G031082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P07AtanH0 : Rat := ((7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS005G031082P07AtanH1 : Rat := ((8726990933215534520283881839658685766896026841061494003712987822743708659127735794843 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS005G031082P07AtanH2 : Rat := ((17726328167477406738193190827842903255478222852730706248933943133 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS005G031082P07AtanH3 : Rat := ((8575959888646366218900947362261304693497519 : Rat) / (693 * 2 ^ 136))
def q11EdgeS005G031082P07AtanH4 : Rat := ((3227442916560436064015 : Rat) / (99 * 2 ^ 68))
def q11EdgeS005G031082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P07AtanP1 : Rat := ((2131560045827224489 : Rat) / (1 * 2 ^ 68))
def q11EdgeS005G031082P07AtanP2 : Rat := ((4543548228966959363680184365201311121 : Rat) / (1 * 2 ^ 136))
def q11EdgeS005G031082P07AtanP3 : Rat := ((9684845871155016566713353108600908838067204419199242169 : Rat) / (1 * 2 ^ 204))
def q11EdgeS005G031082P07AtanP4 : Rat := ((20643830508948792991729228873456231064650376283318262425050172497438276641 : Rat) / (1 * 2 ^ 272))
def q11EdgeS005G031082P07AtanP5 : Rat := ((44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449 : Rat) / (1 * 2 ^ 340))
def q11EdgeS005G031082P07AtanP6 : Rat := ((93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS005G031082P07AtanH6_exact : hsum (-q11EdgeS005G031082P07AtanDown ^ 2) 6 0 = q11EdgeS005G031082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge8 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (-2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P07AtanH5_exact : hsum (-q11EdgeS005G031082P07AtanDown ^ 2) 5 1 = q11EdgeS005G031082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge8 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (-2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2131560045827224489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH6)) = q11EdgeS005G031082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P07AtanDown ^ 2) 5 0 q11EdgeS005G031082P07AtanH6 q11EdgeS005G031082P07AtanH5 q11EdgeS005G031082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3e53bf4fa398780e : q11EdgeS005G031082P07AtanH4 = N3.frac (3227442916560436064015) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanH4_exact : hsum (-q11EdgeS005G031082P07AtanDown ^ 2) 4 2 = q11EdgeS005G031082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge8 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (-2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P07AtanH4 = N3.frac (3227442916560436064015) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_3e53bf4fa398780e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2131560045827224489 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-2131560045827224489 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH5) = N3.frac (-2131560045827224489) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-2131560045827224489 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3227442916560436064015 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH5)) = N3.frac (3227442916560436064015) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3227442916560436064015 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3227442916560436064015 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH5)) = q11EdgeS005G031082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P07AtanDown ^ 2) 4 1 q11EdgeS005G031082P07AtanH5 q11EdgeS005G031082P07AtanH4 q11EdgeS005G031082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_30d55c870dc9fe43 : q11EdgeS005G031082P07AtanH3 = N3.frac (8575959888646366218900947362261304693497519) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanH3_exact : hsum (-q11EdgeS005G031082P07AtanDown ^ 2) 3 3 = q11EdgeS005G031082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge8 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (-2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P07AtanH3 = N3.frac (8575959888646366218900947362261304693497519) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_30d55c870dc9fe43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P07AtanH4 = N3.frac (3227442916560436064015) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_3e53bf4fa398780e
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2131560045827224489 : Int) * (3227442916560436064015 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-6879488371128314159259812641346979663335 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH4) = N3.frac (-6879488371128314159259812641346979663335) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-6879488371128314159259812641346979663335 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8575959888646366218900947362261304693497519 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH4)) = N3.frac (8575959888646366218900947362261304693497519) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8575959888646366218900947362261304693497519 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8575959888646366218900947362261304693497519 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH4)) = q11EdgeS005G031082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P07AtanDown ^ 2) 3 2 q11EdgeS005G031082P07AtanH4 q11EdgeS005G031082P07AtanH3 q11EdgeS005G031082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e2d77bed712fd1a : q11EdgeS005G031082P07AtanH2 = N3.frac (17726328167477406738193190827842903255478222852730706248933943133) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanH2_exact : hsum (-q11EdgeS005G031082P07AtanDown ^ 2) 2 4 = q11EdgeS005G031082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge8 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (-2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P07AtanH2 = N3.frac (17726328167477406738193190827842903255478222852730706248933943133) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_3e2d77bed712fd1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P07AtanH3 = N3.frac (8575959888646366218900947362261304693497519) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_30d55c870dc9fe43
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2131560045827224489 : Int) * (8575959888646366218900947362261304693497519 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-18280173453255487403216970407181536257592788466580141777542791 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH3) = N3.frac (-18280173453255487403216970407181536257592788466580141777542791) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-18280173453255487403216970407181536257592788466580141777542791 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17726328167477406738193190827842903255478222852730706248933943133 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH3)) = N3.frac (17726328167477406738193190827842903255478222852730706248933943133) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17726328167477406738193190827842903255478222852730706248933943133 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17726328167477406738193190827842903255478222852730706248933943133 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH3)) = q11EdgeS005G031082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P07AtanDown ^ 2) 2 3 q11EdgeS005G031082P07AtanH3 q11EdgeS005G031082P07AtanH2 q11EdgeS005G031082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_df1a4054e1a39258 : q11EdgeS005G031082P07AtanH1 = N3.frac (8726990933215534520283881839658685766896026841061494003712987822743708659127735794843) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanH1_exact : hsum (-q11EdgeS005G031082P07AtanDown ^ 2) 1 5 = q11EdgeS005G031082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge8 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (-2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P07AtanH1 = N3.frac (8726990933215534520283881839658685766896026841061494003712987822743708659127735794843) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_df1a4054e1a39258
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P07AtanH2 = N3.frac (17726328167477406738193190827842903255478222852730706248933943133) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_3e2d77bed712fd1a
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2131560045827224489 : Int) * (17726328167477406738193190827842903255478222852730706248933943133 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-37784732881016561403534185267737425182019639818276101934837697757988408887950984037 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH2) = N3.frac (-37784732881016561403534185267737425182019639818276101934837697757988408887950984037) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-37784732881016561403534185267737425182019639818276101934837697757988408887950984037 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8726990933215534520283881839658685766896026841061494003712987822743708659127735794843 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH2)) = N3.frac (8726990933215534520283881839658685766896026841061494003712987822743708659127735794843) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8726990933215534520283881839658685766896026841061494003712987822743708659127735794843 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8726990933215534520283881839658685766896026841061494003712987822743708659127735794843 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH2)) = q11EdgeS005G031082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P07AtanDown ^ 2) 1 4 q11EdgeS005G031082P07AtanH2 q11EdgeS005G031082P07AtanH1 q11EdgeS005G031082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_070a0dee5c48a45d : q11EdgeS005G031082P07AtanH0 = N3.frac (7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanH0_exact : hsum (-q11EdgeS005G031082P07AtanDown ^ 2) 0 6 = q11EdgeS005G031082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge8 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (-2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P07AtanH0 = N3.frac (7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_070a0dee5c48a45d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P07AtanH1 = N3.frac (8726990933215534520283881839658685766896026841061494003712987822743708659127735794843) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_df1a4054e1a39258
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2131560045827224489 : Int) * (8726990933215534520283881839658685766896026841061494003712987822743708659127735794843 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-18602105193538677371992218257321245307673790751586384926049065085330072107249593145115472276551009510227 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH1) = N3.frac (-18602105193538677371992218257321245307673790751586384926049065085330072107249593145115472276551009510227) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-18602105193538677371992218257321245307673790751586384926049065085330072107249593145115472276551009510227 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH1)) = N3.frac (7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P07AtanDown ^ 2)) * q11EdgeS005G031082P07AtanH1)) = q11EdgeS005G031082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P07AtanDown ^ 2) 0 5 q11EdgeS005G031082P07AtanH1 q11EdgeS005G031082P07AtanH0 q11EdgeS005G031082P07AtanH1_exact hBridge33
theorem q11EdgeS005G031082P07AtanP0_exact : (q11EdgeS005G031082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_43e1aae62f3fcfe8 : q11EdgeS005G031082P07AtanP1 = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanP1_exact : (q11EdgeS005G031082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P07AtanP1 = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_43e1aae62f3fcfe8
  have hBridge2 : q11EdgeS005G031082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge10 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2131560045827224489 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P07AtanP0 * (q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2131560045827224489 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (2131560045827224489 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P07AtanP0 * (q11EdgeS005G031082P07AtanDown ^ 2)) = q11EdgeS005G031082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07AtanDown ^ 2) 0 q11EdgeS005G031082P07AtanP0 q11EdgeS005G031082P07AtanP1 q11EdgeS005G031082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f35500c66f7af7ef : q11EdgeS005G031082P07AtanP2 = N3.frac (4543548228966959363680184365201311121) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanP2_exact : (q11EdgeS005G031082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P07AtanP2 = N3.frac (4543548228966959363680184365201311121) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f35500c66f7af7ef
  have hBridge2 : q11EdgeS005G031082P07AtanP1 = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_43e1aae62f3fcfe8
  have hBridge3 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge10 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2131560045827224489 : Int) * (2131560045827224489 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (4543548228966959363680184365201311121 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P07AtanP1 * (q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (4543548228966959363680184365201311121) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4543548228966959363680184365201311121 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (4543548228966959363680184365201311121 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P07AtanP1 * (q11EdgeS005G031082P07AtanDown ^ 2)) = q11EdgeS005G031082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07AtanDown ^ 2) 1 q11EdgeS005G031082P07AtanP1 q11EdgeS005G031082P07AtanP2 q11EdgeS005G031082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ae560ac6a651b12 : q11EdgeS005G031082P07AtanP3 = N3.frac (9684845871155016566713353108600908838067204419199242169) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanP3_exact : (q11EdgeS005G031082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P07AtanP3 = N3.frac (9684845871155016566713353108600908838067204419199242169) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_4ae560ac6a651b12
  have hBridge2 : q11EdgeS005G031082P07AtanP2 = N3.frac (4543548228966959363680184365201311121) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f35500c66f7af7ef
  have hBridge3 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge10 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4543548228966959363680184365201311121 : Int) * (2131560045827224489 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (9684845871155016566713353108600908838067204419199242169 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P07AtanP2 * (q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (9684845871155016566713353108600908838067204419199242169) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9684845871155016566713353108600908838067204419199242169 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (9684845871155016566713353108600908838067204419199242169 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P07AtanP2 * (q11EdgeS005G031082P07AtanDown ^ 2)) = q11EdgeS005G031082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07AtanDown ^ 2) 2 q11EdgeS005G031082P07AtanP2 q11EdgeS005G031082P07AtanP3 q11EdgeS005G031082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e41d434dd0472d12 : q11EdgeS005G031082P07AtanP4 = N3.frac (20643830508948792991729228873456231064650376283318262425050172497438276641) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanP4_exact : (q11EdgeS005G031082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P07AtanP4 = N3.frac (20643830508948792991729228873456231064650376283318262425050172497438276641) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_e41d434dd0472d12
  have hBridge2 : q11EdgeS005G031082P07AtanP3 = N3.frac (9684845871155016566713353108600908838067204419199242169) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_4ae560ac6a651b12
  have hBridge3 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge10 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9684845871155016566713353108600908838067204419199242169 : Int) * (2131560045827224489 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (20643830508948792991729228873456231064650376283318262425050172497438276641 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P07AtanP3 * (q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (20643830508948792991729228873456231064650376283318262425050172497438276641) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20643830508948792991729228873456231064650376283318262425050172497438276641 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (20643830508948792991729228873456231064650376283318262425050172497438276641 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P07AtanP3 * (q11EdgeS005G031082P07AtanDown ^ 2)) = q11EdgeS005G031082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07AtanDown ^ 2) 3 q11EdgeS005G031082P07AtanP3 q11EdgeS005G031082P07AtanP4 q11EdgeS005G031082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6a1151cf61bef3e2 : q11EdgeS005G031082P07AtanP5 = N3.frac (44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanP5_exact : (q11EdgeS005G031082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P07AtanP5 = N3.frac (44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_6a1151cf61bef3e2
  have hBridge2 : q11EdgeS005G031082P07AtanP4 = N3.frac (20643830508948792991729228873456231064650376283318262425050172497438276641) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_e41d434dd0472d12
  have hBridge3 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge10 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20643830508948792991729228873456231064650376283318262425050172497438276641 : Int) * (2131560045827224489 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P07AtanP4 * (q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P07AtanP4 * (q11EdgeS005G031082P07AtanDown ^ 2)) = q11EdgeS005G031082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07AtanDown ^ 2) 4 q11EdgeS005G031082P07AtanP4 q11EdgeS005G031082P07AtanP5 q11EdgeS005G031082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5226a07aa976788 : q11EdgeS005G031082P07AtanP6 = N3.frac (93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanP6_exact : (q11EdgeS005G031082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P07AtanP6 = N3.frac (93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_b5226a07aa976788
  have hBridge2 : q11EdgeS005G031082P07AtanP5 = N3.frac (44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_6a1151cf61bef3e2
  have hBridge3 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1459986317 : Int) * (-1459986317 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2131560045827224489 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P07AtanDown ^ 2) = (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanDown) := pow_two q11EdgeS005G031082P07AtanDown
  have hBridge10 : (q11EdgeS005G031082P07AtanDown ^ 2) = N3.frac (2131560045827224489) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44003564305704344235913814935069655774905430386058141688687423674827325085167641048391861449 : Int) * (2131560045827224489 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P07AtanP5 * (q11EdgeS005G031082P07AtanDown ^ 2)) = N3.frac (93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P07AtanP5 * (q11EdgeS005G031082P07AtanDown ^ 2)) = q11EdgeS005G031082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P07AtanDown ^ 2) 5 q11EdgeS005G031082P07AtanP5 q11EdgeS005G031082P07AtanP6 q11EdgeS005G031082P07AtanP5_exact hBridge19
def q11EdgeS005G031082P07AtanSeries : QI := ⟨((-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293 : Rat) / (45045 * 2 ^ 442)), ((-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS005G031082P07AtanShifted : QI := ⟨((18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627 : Rat) / (4295825958251953125 * 2 ^ 442)), ((3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS005G031082P07AtanPositive : QI := ⟨((11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279 : Rat) / (859165191650390625 * 2 ^ 442)), ((58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS005G031082P07AtanValue : QI := ⟨((-327634510893 : Rat) / 274877906944), ((-655269021785 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0bfa3a106e3ceca7 : q11EdgeS005G031082P07AtanSeries.lo = N3.frac (-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28382a56b9a11a3b : q11EdgeS005G031082P07AtanSeries.hi = N3.frac (-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanSeries_exact : atser q11EdgeS005G031082P07AtanRatio = q11EdgeS005G031082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P07AtanRatio q11EdgeS005G031082P07AtanDown q11EdgeS005G031082P07AtanUp q11EdgeS005G031082P07AtanH0 q11EdgeS005G031082P07AtanP6 q11EdgeS005G031082P07AtanSeries
    q11EdgeS005G031082P07AtanDown_exact q11EdgeS005G031082P07AtanUp_exact q11EdgeS005G031082P07AtanH0_exact q11EdgeS005G031082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P07AtanDown = N3.frac (-1459986317) (17179869184) := by simp only [q11EdgeS005G031082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P07AtanUp = N3.frac (-93439124287) (1099511627776) := by simp only [q11EdgeS005G031082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P07AtanH0 = N3.frac (7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_070a0dee5c48a45d
  have hBridge7 : q11EdgeS005G031082P07AtanP6 = N3.frac (93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_b5226a07aa976788
  have hInt8 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1459986317 : Int) * 1 < (0 : Int) * 17179869184 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1459986317 : Int) * (7742113426452552912209545283912338178383827857166474253502413169754208761532008082599625041909567646653613 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (-11303379667282713101544438351303893967917093845546482801246312554321743044998247758128858350518520315500165818613321 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanH0) = N3.frac (-11303379667282713101544438351303893967917093845546482801246312554321743044998247758128858350518520315500165818613321) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G031082P07AtanDown) = N3.frac (1459986317) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1459986317) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1459986317 : Int) * (93796239548028371753164857924752648549395493242252503544986959781963049555905101942468686713455587063907824561 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (136941226326175687087409994015387882491627318755154621434674955225095355751214375386494403802604856900507628408296531837 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G031082P07AtanDown) * q11EdgeS005G031082P07AtanP6) = N3.frac (136941226326175687087409994015387882491627318755154621434674955225095355751214375386494403802604856900507628408296531837) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (136941226326175687087409994015387882491627318755154621434674955225095355751214375386494403802604856900507628408296531837 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (136941226326175687087409994015387882491627318755154621434674955225095355751214375386494403802604856900507628408296531837 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G031082P07AtanDown) * q11EdgeS005G031082P07AtanP6) / (13 : Rat)) = N3.frac (136941226326175687087409994015387882491627318755154621434674955225095355751214375386494403802604856900507628408296531837) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-11303379667282713101544438351303893967917093845546482801246312554321743044998247758128858350518520315500165818613321 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (136941226326175687087409994015387882491627318755154621434674955225095355751214375386494403802604856900507628408296531837 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanH0) - (((-q11EdgeS005G031082P07AtanDown) * q11EdgeS005G031082P07AtanP6) / (13 : Rat))) = N3.frac (-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-11303379667282713101544438351303893967917093845546482801246312554321743044998247758128858350518520315500165818613321 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (136941226326175687087409994015387882491627318755154621434674955225095355751214375386494403802604856900507628408296531837 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-43370194793189503194585691597567841174485569279318664222960260384287100294240724819938501176608903971480707123716244247083552633809945883 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanH0) + (((-q11EdgeS005G031082P07AtanDown) * q11EdgeS005G031082P07AtanP6) / (13 : Rat))) = N3.frac (-43370194793189503194585691597567841174485569279318664222960260384287100294240724819938501176608903971480707123716244247083552633809945883) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-93439124287 : Int) * 17179869184 - (-1459986317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge44 : (q11EdgeS005G031082P07AtanUp - q11EdgeS005G031082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-43370194793189503194585691597567841174485569279318664222960260384287100294240724819938501176608903971480707123716244247083552633809945883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanH0) + (((-q11EdgeS005G031082P07AtanDown) * q11EdgeS005G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P07AtanUp - q11EdgeS005G031082P07AtanDown)) = N3.frac (-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G031082P07AtanSeries.lo = N3.frac (-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_0bfa3a106e3ceca7
  have hBridge53 : q11EdgeS005G031082P07AtanSeries.hi = N3.frac (-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_28382a56b9a11a3b
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanH0) - (((-q11EdgeS005G031082P07AtanDown) * q11EdgeS005G031082P07AtanP6) / (13 : Rat))) = q11EdgeS005G031082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G031082P07AtanDown * q11EdgeS005G031082P07AtanH0) + (((-q11EdgeS005G031082P07AtanDown) * q11EdgeS005G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P07AtanUp - q11EdgeS005G031082P07AtanDown)) = q11EdgeS005G031082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7c0cb89bccdb5e07 : q11EdgeS005G031082P07AtanShifted.lo = N3.frac (18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50eb137ea74098a4 : q11EdgeS005G031082P07AtanShifted.hi = N3.frac (3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanShifted_exact : atanS q11EdgeS005G031082P07AtanReduced = q11EdgeS005G031082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P07AtanReduced q11EdgeS005G031082P07AtanRatio q11EdgeS005G031082P07AtanIndex q11EdgeS005G031082P07AtanSeries q11EdgeS005G031082P07AtanShifted
    q11EdgeS005G031082P07AtanIndex_exact q11EdgeS005G031082P07AtanRatio_exact q11EdgeS005G031082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P07AtanSeries.lo = N3.frac (-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_0bfa3a106e3ceca7
  have hBridge9 : q11EdgeS005G031082P07AtanSeries.hi = N3.frac (-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_28382a56b9a11a3b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-43370194793190452197284131995079356925744095917344331200279233605813642591680434730753857092230332377699059175374564764948422128775576293 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G031082P07AtanSeries.lo) = N3.frac (18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-43370194792724233411551992407883637658074066599801937833208290891745272091379230931403506730160534471726691889248123213557502990453458203 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G031082P07AtanSeries.hi) = N3.frac (3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P07AtanShifted.lo = N3.frac (18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7c0cb89bccdb5e07
  have hBridge21 : q11EdgeS005G031082P07AtanShifted.hi = N3.frac (3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_50eb137ea74098a4
  have hInt22 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G031082P07AtanSeries.lo) = q11EdgeS005G031082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G031082P07AtanSeries.hi) = q11EdgeS005G031082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7fc3d222a1014542 : q11EdgeS005G031082P07AtanPositive.lo = N3.frac (11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f7744732f4b02d0 : q11EdgeS005G031082P07AtanPositive.hi = N3.frac (58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P07AtanPositive_exact : atanP q11EdgeS005G031082P07AtanMagnitude = q11EdgeS005G031082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P07AtanMagnitude q11EdgeS005G031082P07AtanReduced q11EdgeS005G031082P07AtanShifted q11EdgeS005G031082P07AtanPositive
    q11EdgeS005G031082P07AtanReduced_exact q11EdgeS005G031082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P07AtanMagnitude = N3.frac (66337211721048281533) (26408962795703125000) := by simp only [q11EdgeS005G031082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26408962795703125000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 26408962795703125000 < (66337211721048281533 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082P07AtanShifted.lo = N3.frac (18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7c0cb89bccdb5e07
  have hBridge24 : q11EdgeS005G031082P07AtanShifted.hi = N3.frac (3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_50eb137ea74098a4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) - (3696781113479521639753431403762878707699333974532129683018577146715305663166132201354634013195941807336519321969066548994014725541460886511486181916049 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P07AtanShifted.hi) = N3.frac (11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) - (18483905567353146110540484929839050958542289826458363811165601092321781470399546617501859617473927333331963551608057652517751125811921703764679975619627 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P07AtanShifted.lo) = N3.frac (58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082P07AtanPositive.lo = N3.frac (11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7fc3d222a1014542
  have hBridge46 : q11EdgeS005G031082P07AtanPositive.hi = N3.frac (58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_5f7744732f4b02d0
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P07AtanShifted.hi) = q11EdgeS005G031082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P07AtanShifted.lo) = q11EdgeS005G031082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082P07AtanValue_exact : atanI q11EdgeS005G031082P07AtanArgument = q11EdgeS005G031082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P07AtanArgument q11EdgeS005G031082P07AtanMagnitude q11EdgeS005G031082P07AtanPositive q11EdgeS005G031082P07AtanValue
    q11EdgeS005G031082P07AtanMagnitude_exact q11EdgeS005G031082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P07AtanArgument = N3.frac (-66337211721048281533) (26408962795703125000) := by simp only [q11EdgeS005G031082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (26408962795703125000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-66337211721048281533 : Int) * 1 < (0 : Int) * 26408962795703125000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P07AtanPositive.lo = N3.frac (11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7fc3d222a1014542
  have hBridge10 : q11EdgeS005G031082P07AtanPositive.hi = N3.frac (58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_5f7744732f4b02d0
  have hBridge11 : (-q11EdgeS005G031082P07AtanPositive.hi) = N3.frac (-58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1310538043572 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) ≤ (-58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28966264692326484274503074889146864110479681385513184882712513954311761723375768180013192731634497459273290784823099053215209476485641143831774281859072 rfl
  have hInt14 : (-58150649184215241543570025573473856409671126691750585877263649221380830906925206782557386676376510630475017421283215830017906287689408921729418906448853 : Int) * 1099511627776 < ((-1310538043572 : Int)+1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19820808109107931877727263753323919257213407700542931378441491010057619843071265487891356925772130390491157300238004030002033077882358856168225718140927 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P07AtanPositive.hi)) = N3.frac (-1310538043572) 1099511627776 := root129_rdn_cert (-1310538043572 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P07AtanPositive.lo) = N3.frac (-11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1310538043570 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (-11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5813155031906038216518963383158948886393689933847944884445223753723749271052042856526088827604482551221821489968763432320394822560715526346405887082495 rfl
  have hInt19 : (-11630129836834155891019883624098268349791118990467189471299579826939160696037664473692845864007698751756972322951781519663352309073744135504116351943279 : Int) * 1099511627776 ≤ (-1310538043570 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3944259528380845013927104345335207787144927883363278367785577239150127042237363877054821103876843018731068127043457184323053688312884473653594112917504 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P07AtanPositive.lo)) = N3.frac (-1310538043570) 1099511627776 := root129_rup_cert (-1310538043570 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P07AtanValue.lo = N3.frac (-327634510893) (274877906944) := by simp only [q11EdgeS005G031082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P07AtanValue.hi = N3.frac (-655269021785) (549755813888) := by simp only [q11EdgeS005G031082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1310538043572 : Int) * 274877906944 = (-327634510893 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P07AtanPositive.hi)) = q11EdgeS005G031082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1310538043570 : Int) * 549755813888 = (-655269021785 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P07AtanPositive.lo)) = q11EdgeS005G031082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P07 : EV := ⟨⟨((191430264937 : Rat) / 549755813888), ((47857566235 : Rat) / 137438953472)⟩, ⟨((124649549059 : Rat) / 549755813888), ((498598196243 : Rat) / 2199023255552)⟩, ⟨((-327634510893 : Rat) / 274877906944), ((-655269021785 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G031082P07AtU_exact : edge q11EdgeS005G031082P07U q11EdgeS005G031082Y = q11EdgeS005G031082P07 := by
  refine q11Edge082_exact q11EdgeS005G031082P07U q11EdgeS005G031082Y q11EdgeS005G031082P07LogArgument q11EdgeS005G031082P07AtanArgument q11EdgeS005G031082P07LogValue q11EdgeS005G031082P07AtanValue q11EdgeS005G031082P07
    q11EdgeS005G031082P07LogArgument_exact q11EdgeS005G031082P07AtanArgument_exact q11EdgeS005G031082P07LogValue_exact q11EdgeS005G031082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P07U = N3.frac (-66337211721048281533) (56915708077006180625) := by simp only [q11EdgeS005G031082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (56915708077006180625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-66337211721048281533 : Int) * 1 < (0 : Int) * 56915708077006180625 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P07LogValue.lo = N3.frac (124649549059) (274877906944) := by simp only [q11EdgeS005G031082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P07LogValue.hi = N3.frac (498598196243) (1099511627776) := by simp only [q11EdgeS005G031082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (124649549059 : Int) * (549755813888 : Int) = (124649549059 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.lo) = N3.frac (124649549059) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (498598196243 : Int) * (2199023255552 : Int) = (498598196243 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.hi) = N3.frac (498598196243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P07AtanValue.lo = N3.frac (-327634510893) (274877906944) := by simp only [q11EdgeS005G031082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P07AtanValue.hi = N3.frac (-655269021785) (549755813888) := by simp only [q11EdgeS005G031082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((498598196243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1700425059309 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1700425059309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (56915708077006180625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (125158965667545392831612846080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-66337211721048281533 : Int) * (-1700425059309 : Int) * (125158965667545392831612846080000 : Int) = (112801457175157214089404054440697 : Int) * 56915708077006180625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.hi) - (1 : Rat))) = N3.frac (112801457175157214089404054440697) (125158965667545392831612846080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-327634510893 : Int) * (3128974141688634820790321152 : Int) = (-1730497521752325448281328125 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P07AtanValue.lo) = N3.frac (-1730497521752325448281328125) (3128974141688634820790321152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (125158965667545392831612846080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (125158965667545392831612846080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((112801457175157214089404054440697 : Int) * 3128974141688634820790321152 + (-1730497521752325448281328125 : Int) * 125158965667545392831612846080000) * (125158965667545392831612846080000 : Int) = (43581556305064196158150929440697 : Int) * 125158965667545392831612846080000 * 3128974141688634820790321152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P07AtanValue.lo)) = N3.frac (43581556305064196158150929440697) (125158965667545392831612846080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((124649549059 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-425106264829 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.lo) - (1 : Rat)) = N3.frac (-425106264829) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (56915708077006180625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-66337211721048281533 : Int) * (-425106264829 : Int) * (31289741416886348207903211520000 : Int) = (28200364293905393642862848102857 : Int) * 56915708077006180625 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.lo) - (1 : Rat))) = N3.frac (28200364293905393642862848102857) (31289741416886348207903211520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-655269021785 : Int) * (6257948283377269641580642304 : Int) = (-3460995043499369104003515625 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P07AtanValue.hi) = N3.frac (-3460995043499369104003515625) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((28200364293905393642862848102857 : Int) * 6257948283377269641580642304 + (-3460995043499369104003515625 : Int) * 31289741416886348207903211520000) * (31289741416886348207903211520000 : Int) = (10895389076408548122845269977857 : Int) * 31289741416886348207903211520000 * 6257948283377269641580642304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P07AtanValue.hi)) = N3.frac (10895389076408548122845269977857) (31289741416886348207903211520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (125158965667545392831612846080000 : Nat) := by decide +kernel
  have hInt79 : (382860529874 : Int) * 125158965667545392831612846080000 ≤ (43581556305064196158150929440697 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (43581556305064196158150929440697 : Int) * 1099511627776 < ((382860529874 : Int)+1) * 125158965667545392831612846080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P07AtanValue.lo))) = N3.frac (382860529874) 1099511627776 := root129_rdn_cert (382860529874 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (31289741416886348207903211520000 : Nat) := by decide +kernel
  have hInt83 : ((382860529880 : Int)-1) * 31289741416886348207903211520000 < (10895389076408548122845269977857 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10895389076408548122845269977857 : Int) * 1099511627776 ≤ (382860529880 : Int) * 31289741416886348207903211520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P07AtanValue.hi))) = N3.frac (382860529880) 1099511627776 := root129_rup_cert (382860529880 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P07.g.lo = N3.frac (191430264937) (549755813888) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (382860529874 : Int) * 549755813888 = (191430264937 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P07AtanValue.lo))) = q11EdgeS005G031082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P07.g.hi = N3.frac (47857566235) (137438953472) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (382860529880 : Int) * 137438953472 = (47857566235 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P07AtanValue.hi))) = q11EdgeS005G031082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P07.l.lo = N3.frac (124649549059) (549755813888) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (124649549059 : Int) * 549755813888 = (124649549059 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.lo) = q11EdgeS005G031082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P07.l.hi = N3.frac (498598196243) (2199023255552) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (498598196243 : Int) * 2199023255552 = (498598196243 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P07LogValue.hi) = q11EdgeS005G031082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P07.a.lo = N3.frac (-327634510893) (274877906944) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-327634510893 : Int) * 274877906944 = (-327634510893 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P07AtanValue.lo = q11EdgeS005G031082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P07.a.hi = N3.frac (-655269021785) (549755813888) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-655269021785 : Int) * 549755813888 = (-655269021785 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P07AtanValue.hi = q11EdgeS005G031082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P07_exact : edge (q11EdgeS005G031082X - pinnedEdge 7) q11EdgeS005G031082Y = q11EdgeS005G031082P07 := by
  rw [q11EdgeS005G031082P07U_exact]
  exact q11EdgeS005G031082P07AtU_exact

end Li2Lean.P0.Q11Data
end
