/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G002.Coordinates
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

def q11EdgeS005G002082P07U : Rat := ((21218733534911595763 : Rat) / 61675387362835950625)
def q11EdgeS005G002082P07LogArgument : Rat := ((5082431630147769783100444495969119552169 : Rat) / 3803853406355864476269460815947437890625)
def q11EdgeS005G002082P07AtanArgument : Rat := ((21218733534911595763 : Rat) / 68060245204687500000)
theorem q11EdgeS005G002082P07U_exact : q11EdgeS005G002082X - pinnedEdge 7 = q11EdgeS005G002082P07U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61675387362835950625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (36 : Int) * 493403098902687605000) * (61675387362835950625 : Int) = (21218733534911595763 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 7) = N3.frac (21218733534911595763) (61675387362835950625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P07U = N3.frac (21218733534911595763) (61675387362835950625) := by simp only [q11EdgeS005G002082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (61675387362835950625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (61675387362835950625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21218733534911595763 : Int) * 61675387362835950625 = (21218733534911595763 : Int) * 61675387362835950625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 7) = q11EdgeS005G002082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P07LogArgument_exact : q11EdgeS005G002082P07U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P07LogArgument := by
  have hBridge1 : q11EdgeS005G002082P07U = N3.frac (21218733534911595763) (61675387362835950625) := by simp only [q11EdgeS005G002082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (61675387362835950625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (61675387362835950625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21218733534911595763 : Int) * (21218733534911595763 : Int) * (3803853406355864476269460815947437890625 : Int) = (450234652825581944328471839719119552169 : Int) * 61675387362835950625 * 61675387362835950625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P07U * q11EdgeS005G002082P07U) = N3.frac (450234652825581944328471839719119552169) (3803853406355864476269460815947437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07U ^ 2) = (q11EdgeS005G002082P07U * q11EdgeS005G002082P07U) := pow_two q11EdgeS005G002082P07U
  have hBridge8 : (q11EdgeS005G002082P07U ^ 2) = N3.frac (450234652825581944328471839719119552169) (3803853406355864476269460815947437890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (108896392327500000 : Int) * (108896392327500000 : Int) * (9737864720271013059249819688825441 : Int) = (11858424261944800867256250000000000 : Int) * 98680619780537521 * 98680619780537521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G002082Y * q11EdgeS005G002082Y) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G002082Y ^ 2) = (q11EdgeS005G002082Y * q11EdgeS005G002082Y) := pow_two q11EdgeS005G002082Y
  have hBridge16 : (q11EdgeS005G002082Y ^ 2) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := hBridge15.trans hBridge14
  have hInt17 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((450234652825581944328471839719119552169 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 3803853406355864476269460815947437890625) * (3803853406355864476269460815947437890625 : Int) = (5082431630147769783100444495969119552169 : Int) * 3803853406355864476269460815947437890625 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P07U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (5082431630147769783100444495969119552169) (3803853406355864476269460815947437890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P07LogArgument = N3.frac (5082431630147769783100444495969119552169) (3803853406355864476269460815947437890625) := by simp only [q11EdgeS005G002082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5082431630147769783100444495969119552169 : Int) * 3803853406355864476269460815947437890625 = (5082431630147769783100444495969119552169 : Int) * 3803853406355864476269460815947437890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P07U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P07AtanArgument_exact : q11EdgeS005G002082P07U / q11EdgeS005G002082Y = q11EdgeS005G002082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P07U = N3.frac (21218733534911595763) (61675387362835950625) := by simp only [q11EdgeS005G002082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (61675387362835950625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21218733534911595763 : Int) * 98680619780537521 * (68060245204687500000 : Int) = (21218733534911595763 : Int) * 61675387362835950625 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P07U / q11EdgeS005G002082Y) = N3.frac (21218733534911595763) (68060245204687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P07AtanArgument = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21218733534911595763 : Int) * 68060245204687500000 = (21218733534911595763 : Int) * 68060245204687500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P07U / q11EdgeS005G002082Y) = q11EdgeS005G002082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P07LogK : Int := 1
def q11EdgeS005G002082P07LogDown : Rat := ((734543642689 : Rat) / 1099511627776)
def q11EdgeS005G002082P07LogUp : Rat := ((367271821345 : Rat) / 549755813888)
def q11EdgeS005G002082P07LogY : Rat := ((-364967985087 : Rat) / 1834055270465)
theorem q11EdgeS005G002082P07LogK_exact : logRed q11EdgeS005G002082P07LogArgument = q11EdgeS005G002082P07LogK := by
  have hBridge1 : q11EdgeS005G002082P07LogArgument = N3.frac (5082431630147769783100444495969119552169) (3803853406355864476269460815947437890625) := by simp only [q11EdgeS005G002082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3803853406355864476269460815947437890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-360455518185442560276981666581713718446 : Int) * 5082431630147769783100444495969119552169 + (481614387091238093840852273560510189343 : Int) * 3803853406355864476269460815947437890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P07LogArgument.num = (5082431630147769783100444495969119552169 : Int) ∧ q11EdgeS005G002082P07LogArgument.den = (3803853406355864476269460815947437890625 : Nat) := N3.canonical hInt2 (-360455518185442560276981666581713718446) (481614387091238093840852273560510189343) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 5082431630147769783100444495969119552169 := by decide +kernel
  have hInt6 : (5082431630147769783100444495969119552169 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5082431630147769783100444495969119552169 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 3803853406355864476269460815947437890625 := by decide +kernel
  have hInt9 : (3803853406355864476269460815947437890625 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3803853406355864476269460815947437890625 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5082431630147769783100444495969119552169 : Int) * 1 * (3803853406355864476269460815947437890625 : Int) = (5082431630147769783100444495969119552169 : Int) * 3803853406355864476269460815947437890625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P07LogArgument / pow2z (0 : Int)) = N3.frac (5082431630147769783100444495969119552169) (3803853406355864476269460815947437890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3803853406355864476269460815947437890625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3803853406355864476269460815947437890625 < (5082431630147769783100444495969119552169 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G002082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (131 : Int) - 131 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5082431630147769783100444495969119552169 : Int) - (Nat.log2 3803853406355864476269460815947437890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G002082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G002082P07LogDown_exact : rdn (q11EdgeS005G002082P07LogArgument / pow2z q11EdgeS005G002082P07LogK) = q11EdgeS005G002082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogArgument = N3.frac (5082431630147769783100444495969119552169) (3803853406355864476269460815947437890625) := by simp only [q11EdgeS005G002082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7607706812711728952538921631894875781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5082431630147769783100444495969119552169 : Int) * 1 * (7607706812711728952538921631894875781250 : Int) = (5082431630147769783100444495969119552169 : Int) * 3803853406355864476269460815947437890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P07LogArgument / pow2z q11EdgeS005G002082P07LogK) = N3.frac (5082431630147769783100444495969119552169) (7607706812711728952538921631894875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7607706812711728952538921631894875781250 : Nat) := by decide +kernel
  have hInt17 : (734543642689 : Int) * 7607706812711728952538921631894875781250 ≤ (5082431630147769783100444495969119552169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5082431630147769783100444495969119552169 : Int) * 1099511627776 < ((734543642689 : Int)+1) * 7607706812711728952538921631894875781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P07LogArgument / pow2z q11EdgeS005G002082P07LogK)) = N3.frac (734543642689) 1099511627776 := root129_rdn_cert (734543642689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P07LogDown = N3.frac (734543642689) (1099511627776) := by simp only [q11EdgeS005G002082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (734543642689 : Int) * 1099511627776 = (734543642689 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P07LogArgument / pow2z q11EdgeS005G002082P07LogK)) = q11EdgeS005G002082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P07LogUp_exact : rup (q11EdgeS005G002082P07LogArgument / pow2z q11EdgeS005G002082P07LogK) = q11EdgeS005G002082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogArgument = N3.frac (5082431630147769783100444495969119552169) (3803853406355864476269460815947437890625) := by simp only [q11EdgeS005G002082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3803853406355864476269460815947437890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7607706812711728952538921631894875781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5082431630147769783100444495969119552169 : Int) * 1 * (7607706812711728952538921631894875781250 : Int) = (5082431630147769783100444495969119552169 : Int) * 3803853406355864476269460815947437890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P07LogArgument / pow2z q11EdgeS005G002082P07LogK) = N3.frac (5082431630147769783100444495969119552169) (7607706812711728952538921631894875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7607706812711728952538921631894875781250 : Nat) := by decide +kernel
  have hInt17 : ((734543642690 : Int)-1) * 7607706812711728952538921631894875781250 < (5082431630147769783100444495969119552169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5082431630147769783100444495969119552169 : Int) * 1099511627776 ≤ (734543642690 : Int) * 7607706812711728952538921631894875781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P07LogArgument / pow2z q11EdgeS005G002082P07LogK)) = N3.frac (734543642690) 1099511627776 := root129_rup_cert (734543642690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P07LogUp = N3.frac (367271821345) (549755813888) := by simp only [q11EdgeS005G002082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (734543642690 : Int) * 549755813888 = (367271821345 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P07LogArgument / pow2z q11EdgeS005G002082P07LogK)) = q11EdgeS005G002082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P07LogY_exact : logCoordinate q11EdgeS005G002082P07LogDown = q11EdgeS005G002082P07LogY := by
  have hBridge1 : q11EdgeS005G002082P07LogDown = N3.frac (734543642689) (1099511627776) := by simp only [q11EdgeS005G002082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((734543642689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364967985087 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P07LogDown - (1 : Rat)) = N3.frac (-364967985087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((734543642689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834055270465 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P07LogDown + (1 : Rat)) = N3.frac (1834055270465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-364967985087 : Int) * 1099511627776 * (1834055270465 : Int) = (-364967985087 : Int) * 1099511627776 * (1834055270465 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P07LogDown - (1 : Rat)) / (q11EdgeS005G002082P07LogDown + (1 : Rat))) = N3.frac (-364967985087) (1834055270465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P07LogDown = ((q11EdgeS005G002082P07LogDown - (1 : Rat)) / (q11EdgeS005G002082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P07LogDown = N3.frac (-364967985087) (1834055270465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-364967985087 : Int) * 1834055270465 = (-364967985087 : Int) * 1834055270465 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P07LogDown = q11EdgeS005G002082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P07LogH0 : Rat := ((33608435125913057621934082984955968852173211579858050138825337190025981534594386846099842869876440438866060770780746748787868 : Rat) / 33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125)
def q11EdgeS005G002082P07LogH1 : Rat := ((10099085441742179256399223380133440435072316722463221205899866238652491095424577738762864812062588141 : Rat) / 29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375)
def q11EdgeS005G002082P07LogH2 : Rat := ((603237646955103501134569841071089600515746985120145001274803271728265867488 : Rat) / 2930658678046736866548882993019988171075722885397610110637323331610774578125)
def q11EdgeS005G002082P07LogH3 : Rat := ((128421186197003239830468519431261787438343878057527 : Rat) / 871245207763630035203664297398613377143593515298125)
def q11EdgeS005G002082P07LogH4 : Rat := ((38200160757571069204056596 : Rat) / 333012114776923985830306275)
def q11EdgeS005G002082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P07LogP1 : Rat := ((133201630138464654397569 : Rat) / 3363758735120444301316225)
def q11EdgeS005G002082P07LogP2 : Rat := ((17742674271544335345458178192378224210313109761 : Rat) / 11314872828099091366281354511670303599267448250625)
def q11EdgeS005G002082P07LogP3 : Rat := ((2363353135985501346379668138787680015155627728715156625790860428571009 : Rat) / 38060502312295283981154324584675171052931466044124806631653549761178890625)
def q11EdgeS005G002082P07LogP4 : Rat := ((314802490306121310898609730809199888188032692168974573815400435411652039708093065342433477121 : Rat) / 128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625)
def q11EdgeS005G002082P07LogP5 : Rat := ((41932204880423575613162733541763413012642075693073072669660200390615706179881403448059104386231202052702116199518849 : Rat) / 430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625)
def q11EdgeS005G002082P07LogP6 : Rat := ((5585438045372503618997432095843095966151095433020633973413460833297373139622680958228729020285326218110063610186356956048770028589755278081 : Rat) / 1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625)
theorem q11EdgeS005G002082P07LogH6_exact : hsum (q11EdgeS005G002082P07LogY ^ 2) 6 0 = q11EdgeS005G002082P07LogH6 := by
  have hBridge1 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge8 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P07LogH5_exact : hsum (q11EdgeS005G002082P07LogY ^ 2) 5 1 = q11EdgeS005G002082P07LogH5 := by
  have hBridge1 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge8 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133201630138464654397569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3363758735120444301316225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH6)) = q11EdgeS005G002082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 5 0 q11EdgeS005G002082P07LogH6 q11EdgeS005G002082P07LogH5 q11EdgeS005G002082P07LogH6_exact hBridge32
theorem q11EdgeS005G002082P07LogH4_exact : hsum (q11EdgeS005G002082P07LogY ^ 2) 4 2 = q11EdgeS005G002082P07LogH4 := by
  have hBridge1 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge8 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogH4 = N3.frac (38200160757571069204056596) (333012114776923985830306275) := by simp only [q11EdgeS005G002082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37001346086324887314478475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133201630138464654397569 : Int) * (1 : Int) * (37001346086324887314478475 : Int) = (133201630138464654397569 : Int) * 3363758735120444301316225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH5) = N3.frac (133201630138464654397569) (37001346086324887314478475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37001346086324887314478475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (333012114776923985830306275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37001346086324887314478475 + (133201630138464654397569 : Int) * 9) * (333012114776923985830306275 : Int) = (38200160757571069204056596 : Int) * 9 * 37001346086324887314478475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH5)) = N3.frac (38200160757571069204056596) (333012114776923985830306275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333012114776923985830306275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (333012114776923985830306275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38200160757571069204056596 : Int) * 333012114776923985830306275 = (38200160757571069204056596 : Int) * 333012114776923985830306275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH5)) = q11EdgeS005G002082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 4 1 q11EdgeS005G002082P07LogH5 q11EdgeS005G002082P07LogH4 q11EdgeS005G002082P07LogH5_exact hBridge32
theorem q11EdgeS005G002082P07LogH3_exact : hsum (q11EdgeS005G002082P07LogY ^ 2) 3 3 = q11EdgeS005G002082P07LogH3 := by
  have hBridge1 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge8 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogH3 = N3.frac (128421186197003239830468519431261787438343878057527) (871245207763630035203664297398613377143593515298125) := by simp only [q11EdgeS005G002082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P07LogH4 = N3.frac (38200160757571069204056596) (333012114776923985830306275) := by simp only [q11EdgeS005G002082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (333012114776923985830306275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (124463601109090005029094899628373339591941930756875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133201630138464654397569 : Int) * (38200160757571069204056596 : Int) * (124463601109090005029094899628373339591941930756875 : Int) = (565369298273319257339088543269778263771706757236 : Int) * 3363758735120444301316225 * 333012114776923985830306275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH4) = N3.frac (565369298273319257339088543269778263771706757236) (124463601109090005029094899628373339591941930756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (124463601109090005029094899628373339591941930756875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (871245207763630035203664297398613377143593515298125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 124463601109090005029094899628373339591941930756875 + (565369298273319257339088543269778263771706757236 : Int) * 7) * (871245207763630035203664297398613377143593515298125 : Int) = (128421186197003239830468519431261787438343878057527 : Int) * 7 * 124463601109090005029094899628373339591941930756875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH4)) = N3.frac (128421186197003239830468519431261787438343878057527) (871245207763630035203664297398613377143593515298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (871245207763630035203664297398613377143593515298125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (871245207763630035203664297398613377143593515298125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128421186197003239830468519431261787438343878057527 : Int) * 871245207763630035203664297398613377143593515298125 = (128421186197003239830468519431261787438343878057527 : Int) * 871245207763630035203664297398613377143593515298125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH4)) = q11EdgeS005G002082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 3 2 q11EdgeS005G002082P07LogH4 q11EdgeS005G002082P07LogH3 q11EdgeS005G002082P07LogH4_exact hBridge32
theorem q11EdgeS005G002082P07LogH2_exact : hsum (q11EdgeS005G002082P07LogY ^ 2) 2 4 = q11EdgeS005G002082P07LogH2 := by
  have hBridge1 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge8 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogH2 = N3.frac (603237646955103501134569841071089600515746985120145001274803271728265867488) (2930658678046736866548882993019988171075722885397610110637323331610774578125) := by simp only [q11EdgeS005G002082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P07LogH3 = N3.frac (128421186197003239830468519431261787438343878057527) (871245207763630035203664297398613377143593515298125) := by simp only [q11EdgeS005G002082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (871245207763630035203664297398613377143593515298125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2930658678046736866548882993019988171075722885397610110637323331610774578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133201630138464654397569 : Int) * (128421186197003239830468519431261787438343878057527 : Int) * (2930658678046736866548882993019988171075722885397610110637323331610774578125 : Int) = (17105911345756127824793242467091966300602408040622979147338605406110951863 : Int) * 3363758735120444301316225 * 871245207763630035203664297398613377143593515298125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH3) = N3.frac (17105911345756127824793242467091966300602408040622979147338605406110951863) (2930658678046736866548882993019988171075722885397610110637323331610774578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2930658678046736866548882993019988171075722885397610110637323331610774578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2930658678046736866548882993019988171075722885397610110637323331610774578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2930658678046736866548882993019988171075722885397610110637323331610774578125 + (17105911345756127824793242467091966300602408040622979147338605406110951863 : Int) * 5) * (2930658678046736866548882993019988171075722885397610110637323331610774578125 : Int) = (603237646955103501134569841071089600515746985120145001274803271728265867488 : Int) * 5 * 2930658678046736866548882993019988171075722885397610110637323331610774578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH3)) = N3.frac (603237646955103501134569841071089600515746985120145001274803271728265867488) (2930658678046736866548882993019988171075722885397610110637323331610774578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2930658678046736866548882993019988171075722885397610110637323331610774578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2930658678046736866548882993019988171075722885397610110637323331610774578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (603237646955103501134569841071089600515746985120145001274803271728265867488 : Int) * 2930658678046736866548882993019988171075722885397610110637323331610774578125 = (603237646955103501134569841071089600515746985120145001274803271728265867488 : Int) * 2930658678046736866548882993019988171075722885397610110637323331610774578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH3)) = q11EdgeS005G002082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 2 3 q11EdgeS005G002082P07LogH3 q11EdgeS005G002082P07LogH2 q11EdgeS005G002082P07LogH3_exact hBridge32
theorem q11EdgeS005G002082P07LogH1_exact : hsum (q11EdgeS005G002082P07LogY ^ 2) 1 5 = q11EdgeS005G002082P07LogH1 := by
  have hBridge1 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge8 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogH1 = N3.frac (10099085441742179256399223380133440435072316722463221205899866238652491095424577738762864812062588141) (29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375) := by simp only [q11EdgeS005G002082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P07LogH2 = N3.frac (603237646955103501134569841071089600515746985120145001274803271728265867488) (2930658678046736866548882993019988171075722885397610110637323331610774578125) := by simp only [q11EdgeS005G002082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2930658678046736866548882993019988171075722885397610110637323331610774578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9858028727936245009974005279951669100102138080956844578180451500006148937707047190544452706592578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133201630138464654397569 : Int) * (603237646955103501134569841071089600515746985120145001274803271728265867488 : Int) * (9858028727936245009974005279951669100102138080956844578180451500006148937707047190544452706592578125 : Int) = (80352237935311415475072700060590444990059547168792209239804912882114052572510182739470701823336672 : Int) * 3363758735120444301316225 * 2930658678046736866548882993019988171075722885397610110637323331610774578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH2) = N3.frac (80352237935311415475072700060590444990059547168792209239804912882114052572510182739470701823336672) (9858028727936245009974005279951669100102138080956844578180451500006148937707047190544452706592578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9858028727936245009974005279951669100102138080956844578180451500006148937707047190544452706592578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9858028727936245009974005279951669100102138080956844578180451500006148937707047190544452706592578125 + (80352237935311415475072700060590444990059547168792209239804912882114052572510182739470701823336672 : Int) * 3) * (29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375 : Int) = (10099085441742179256399223380133440435072316722463221205899866238652491095424577738762864812062588141 : Int) * 3 * 9858028727936245009974005279951669100102138080956844578180451500006148937707047190544452706592578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH2)) = N3.frac (10099085441742179256399223380133440435072316722463221205899866238652491095424577738762864812062588141) (29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10099085441742179256399223380133440435072316722463221205899866238652491095424577738762864812062588141 : Int) * 29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375 = (10099085441742179256399223380133440435072316722463221205899866238652491095424577738762864812062588141 : Int) * 29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH2)) = q11EdgeS005G002082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 1 4 q11EdgeS005G002082P07LogH2 q11EdgeS005G002082P07LogH1 q11EdgeS005G002082P07LogH2_exact hBridge32
theorem q11EdgeS005G002082P07LogH0_exact : hsum (q11EdgeS005G002082P07LogY ^ 2) 0 6 = q11EdgeS005G002082P07LogH0 := by
  have hBridge1 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge8 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P07LogH0 = N3.frac (33608435125913057621934082984955968852173211579858050138825337190025981534594386846099842869876440438866060770780746748787868) (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125) := by simp only [q11EdgeS005G002082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P07LogH1 = N3.frac (10099085441742179256399223380133440435072316722463221205899866238652491095424577738762864812062588141) (29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375) := by simp only [q11EdgeS005G002082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133201630138464654397569 : Int) * (10099085441742179256399223380133440435072316722463221205899866238652491095424577738762864812062588141 : Int) * (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 : Int) = (448404881249231564042305264299725366481937299665509419987325879601282982153580607755268382815712271224368174584993106209743 : Int) * 3363758735120444301316225 * 29574086183808735029922015839855007300306414242870533734541354500018446813121141571633358119777734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH1) = N3.frac (448404881249231564042305264299725366481937299665509419987325879601282982153580607755268382815712271224368174584993106209743) (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 + (448404881249231564042305264299725366481937299665509419987325879601282982153580607755268382815712271224368174584993106209743 : Int) * 1) * (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 : Int) = (33608435125913057621934082984955968852173211579858050138825337190025981534594386846099842869876440438866060770780746748787868 : Int) * 1 * 33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH1)) = N3.frac (33608435125913057621934082984955968852173211579858050138825337190025981534594386846099842869876440438866060770780746748787868) (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33608435125913057621934082984955968852173211579858050138825337190025981534594386846099842869876440438866060770780746748787868 : Int) * 33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 = (33608435125913057621934082984955968852173211579858050138825337190025981534594386846099842869876440438866060770780746748787868 : Int) * 33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P07LogY ^ 2) * q11EdgeS005G002082P07LogH1)) = q11EdgeS005G002082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 0 5 q11EdgeS005G002082P07LogH1 q11EdgeS005G002082P07LogH0 q11EdgeS005G002082P07LogH1_exact hBridge32
theorem q11EdgeS005G002082P07LogP0_exact : (q11EdgeS005G002082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P07LogP0 := by
  have hBridge1 : q11EdgeS005G002082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P07LogP1_exact : (q11EdgeS005G002082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P07LogP1 := by
  have hBridge1 : q11EdgeS005G002082P07LogP1 = N3.frac (133201630138464654397569) (3363758735120444301316225) := by simp only [q11EdgeS005G002082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge10 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (133201630138464654397569 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1 * 3363758735120444301316225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P07LogP0 * (q11EdgeS005G002082P07LogY ^ 2)) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (133201630138464654397569 : Int) * 3363758735120444301316225 = (133201630138464654397569 : Int) * 3363758735120444301316225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P07LogP0 * (q11EdgeS005G002082P07LogY ^ 2)) = q11EdgeS005G002082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 0 q11EdgeS005G002082P07LogP0 q11EdgeS005G002082P07LogP1 q11EdgeS005G002082P07LogP0_exact hBridge19
theorem q11EdgeS005G002082P07LogP2_exact : (q11EdgeS005G002082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P07LogP2 := by
  have hBridge1 : q11EdgeS005G002082P07LogP2 = N3.frac (17742674271544335345458178192378224210313109761) (11314872828099091366281354511670303599267448250625) := by simp only [q11EdgeS005G002082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P07LogP1 = N3.frac (133201630138464654397569) (3363758735120444301316225) := by simp only [q11EdgeS005G002082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge10 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge9.trans hBridge8
  have hInt11 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11314872828099091366281354511670303599267448250625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (133201630138464654397569 : Int) * (133201630138464654397569 : Int) * (11314872828099091366281354511670303599267448250625 : Int) = (17742674271544335345458178192378224210313109761 : Int) * 3363758735120444301316225 * 3363758735120444301316225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P07LogP1 * (q11EdgeS005G002082P07LogY ^ 2)) = N3.frac (17742674271544335345458178192378224210313109761) (11314872828099091366281354511670303599267448250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11314872828099091366281354511670303599267448250625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11314872828099091366281354511670303599267448250625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17742674271544335345458178192378224210313109761 : Int) * 11314872828099091366281354511670303599267448250625 = (17742674271544335345458178192378224210313109761 : Int) * 11314872828099091366281354511670303599267448250625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P07LogP1 * (q11EdgeS005G002082P07LogY ^ 2)) = q11EdgeS005G002082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 1 q11EdgeS005G002082P07LogP1 q11EdgeS005G002082P07LogP2 q11EdgeS005G002082P07LogP1_exact hBridge19
theorem q11EdgeS005G002082P07LogP3_exact : (q11EdgeS005G002082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P07LogP3 := by
  have hBridge1 : q11EdgeS005G002082P07LogP3 = N3.frac (2363353135985501346379668138787680015155627728715156625790860428571009) (38060502312295283981154324584675171052931466044124806631653549761178890625) := by simp only [q11EdgeS005G002082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P07LogP2 = N3.frac (17742674271544335345458178192378224210313109761) (11314872828099091366281354511670303599267448250625) := by simp only [q11EdgeS005G002082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge10 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge9.trans hBridge8
  have hInt11 : (11314872828099091366281354511670303599267448250625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38060502312295283981154324584675171052931466044124806631653549761178890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17742674271544335345458178192378224210313109761 : Int) * (133201630138464654397569 : Int) * (38060502312295283981154324584675171052931466044124806631653549761178890625 : Int) = (2363353135985501346379668138787680015155627728715156625790860428571009 : Int) * 11314872828099091366281354511670303599267448250625 * 3363758735120444301316225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P07LogP2 * (q11EdgeS005G002082P07LogY ^ 2)) = N3.frac (2363353135985501346379668138787680015155627728715156625790860428571009) (38060502312295283981154324584675171052931466044124806631653549761178890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38060502312295283981154324584675171052931466044124806631653549761178890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38060502312295283981154324584675171052931466044124806631653549761178890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2363353135985501346379668138787680015155627728715156625790860428571009 : Int) * 38060502312295283981154324584675171052931466044124806631653549761178890625 = (2363353135985501346379668138787680015155627728715156625790860428571009 : Int) * 38060502312295283981154324584675171052931466044124806631653549761178890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P07LogP2 * (q11EdgeS005G002082P07LogY ^ 2)) = q11EdgeS005G002082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 2 q11EdgeS005G002082P07LogP2 q11EdgeS005G002082P07LogP3 q11EdgeS005G002082P07LogP2_exact hBridge19
theorem q11EdgeS005G002082P07LogP4_exact : (q11EdgeS005G002082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P07LogP4 := by
  have hBridge1 : q11EdgeS005G002082P07LogP4 = N3.frac (314802490306121310898609730809199888188032692168974573815400435411652039708093065342433477121) (128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625) := by simp only [q11EdgeS005G002082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P07LogP3 = N3.frac (2363353135985501346379668138787680015155627728715156625790860428571009) (38060502312295283981154324584675171052931466044124806631653549761178890625) := by simp only [q11EdgeS005G002082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge10 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge9.trans hBridge8
  have hInt11 : (38060502312295283981154324584675171052931466044124806631653549761178890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2363353135985501346379668138787680015155627728715156625790860428571009 : Int) * (133201630138464654397569 : Int) * (128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625 : Int) = (314802490306121310898609730809199888188032692168974573815400435411652039708093065342433477121 : Int) * 38060502312295283981154324584675171052931466044124806631653549761178890625 * 3363758735120444301316225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P07LogP3 * (q11EdgeS005G002082P07LogY ^ 2)) = N3.frac (314802490306121310898609730809199888188032692168974573815400435411652039708093065342433477121) (128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (314802490306121310898609730809199888188032692168974573815400435411652039708093065342433477121 : Int) * 128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625 = (314802490306121310898609730809199888188032692168974573815400435411652039708093065342433477121 : Int) * 128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P07LogP3 * (q11EdgeS005G002082P07LogY ^ 2)) = q11EdgeS005G002082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 3 q11EdgeS005G002082P07LogP3 q11EdgeS005G002082P07LogP4 q11EdgeS005G002082P07LogP3_exact hBridge19
theorem q11EdgeS005G002082P07LogP5_exact : (q11EdgeS005G002082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P07LogP5 := by
  have hBridge1 : q11EdgeS005G002082P07LogP5 = N3.frac (41932204880423575613162733541763413012642075693073072669660200390615706179881403448059104386231202052702116199518849) (430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625) := by simp only [q11EdgeS005G002082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P07LogP4 = N3.frac (314802490306121310898609730809199888188032692168974573815400435411652039708093065342433477121) (128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625) := by simp only [q11EdgeS005G002082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge10 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge9.trans hBridge8
  have hInt11 : (128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (314802490306121310898609730809199888188032692168974573815400435411652039708093065342433477121 : Int) * (133201630138464654397569 : Int) * (430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625 : Int) = (41932204880423575613162733541763413012642075693073072669660200390615706179881403448059104386231202052702116199518849 : Int) * 128026347116055129999662406233138559741586208843595384132213655844235700489701911565512372812890625 * 3363758735120444301316225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P07LogP4 * (q11EdgeS005G002082P07LogY ^ 2)) = N3.frac (41932204880423575613162733541763413012642075693073072669660200390615706179881403448059104386231202052702116199518849) (430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41932204880423575613162733541763413012642075693073072669660200390615706179881403448059104386231202052702116199518849 : Int) * 430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625 = (41932204880423575613162733541763413012642075693073072669660200390615706179881403448059104386231202052702116199518849 : Int) * 430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P07LogP4 * (q11EdgeS005G002082P07LogY ^ 2)) = q11EdgeS005G002082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 4 q11EdgeS005G002082P07LogP4 q11EdgeS005G002082P07LogP5 q11EdgeS005G002082P07LogP4_exact hBridge19
theorem q11EdgeS005G002082P07LogP6_exact : (q11EdgeS005G002082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P07LogP6 := by
  have hBridge1 : q11EdgeS005G002082P07LogP6 = N3.frac (5585438045372503618997432095843095966151095433020633973413460833297373139622680958228729020285326218110063610186356956048770028589755278081) (1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625) := by simp only [q11EdgeS005G002082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P07LogP5 = N3.frac (41932204880423575613162733541763413012642075693073072669660200390615706179881403448059104386231202052702116199518849) (430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625) := by simp only [q11EdgeS005G002082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge10 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge9.trans hBridge8
  have hInt11 : (430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41932204880423575613162733541763413012642075693073072669660200390615706179881403448059104386231202052702116199518849 : Int) * (133201630138464654397569 : Int) * (1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625 : Int) = (5585438045372503618997432095843095966151095433020633973413460833297373139622680958228729020285326218110063610186356956048770028589755278081 : Int) * 430649743437192546206386723644886279034951614028474554790104042992528552629101379718760707624165300878463540210334462890625 * 3363758735120444301316225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P07LogP5 * (q11EdgeS005G002082P07LogY ^ 2)) = N3.frac (5585438045372503618997432095843095966151095433020633973413460833297373139622680958228729020285326218110063610186356956048770028589755278081) (1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5585438045372503618997432095843095966151095433020633973413460833297373139622680958228729020285326218110063610186356956048770028589755278081 : Int) * 1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625 = (5585438045372503618997432095843095966151095433020633973413460833297373139622680958228729020285326218110063610186356956048770028589755278081 : Int) * 1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P07LogP5 * (q11EdgeS005G002082P07LogY ^ 2)) = q11EdgeS005G002082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07LogY ^ 2) 5 q11EdgeS005G002082P07LogP5 q11EdgeS005G002082P07LogP6 q11EdgeS005G002082P07LogP5_exact hBridge19
def q11EdgeS005G002082P07LogPositive : QI := ⟨((318611208119 : Rat) / 1099511627776), ((318611211635 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P07LogPositive_exact : logPos q11EdgeS005G002082P07LogArgument q11EdgeS005G002082P07LogK = q11EdgeS005G002082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P07LogArgument q11EdgeS005G002082P07LogK q11EdgeS005G002082P07LogDown q11EdgeS005G002082P07LogUp q11EdgeS005G002082P07LogY q11EdgeS005G002082P07LogH0 q11EdgeS005G002082P07LogP6 q11EdgeS005G002082P07LogPositive
    q11EdgeS005G002082P07LogDown_exact q11EdgeS005G002082P07LogUp_exact q11EdgeS005G002082P07LogY_exact q11EdgeS005G002082P07LogH0_exact q11EdgeS005G002082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P07LogDown = N3.frac (734543642689) (1099511627776) := by simp only [q11EdgeS005G002082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P07LogUp = N3.frac (367271821345) (549755813888) := by simp only [q11EdgeS005G002082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P07LogY = N3.frac (-364967985087) (1834055270465) := by simp only [q11EdgeS005G002082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P07LogH0 = N3.frac (33608435125913057621934082984955968852173211579858050138825337190025981534594386846099842869876440438866060770780746748787868) (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125) := by simp only [q11EdgeS005G002082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P07LogP6 = N3.frac (5585438045372503618997432095843095966151095433020633973413460833297373139622680958228729020285326218110063610186356956048770028589755278081) (1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625) := by simp only [q11EdgeS005G002082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (734543642689 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834055270465 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-364967985087 : Int) * 1 < (0 : Int) * 1834055270465 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082P07LogY) = N3.frac (364967985087) (1834055270465) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364967985087) (1834055270465))
  have hInt18 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-364967985087 : Int) * (33608435125913057621934082984955968852173211579858050138825337190025981534594386846099842869876440438866060770780746748787868 : Int) * (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 : Int) = (-12266002849831643781420610082950430485391589191418528552643703943267148913860381553041276416646107995624712202580743304758334343550524516 : Int) * 1834055270465 * 33160030244663826057891777720656243485691274280192540718838011310424698552440806238344574487060728167641692596195753642578125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0) = N3.frac (-12266002849831643781420610082950430485391589191418528552643703943267148913860381553041276416646107995624712202580743304758334343550524516) (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12266002849831643781420610082950430485391589191418528552643703943267148913860381553041276416646107995624712202580743304758334343550524516 : Int) * (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 : Int) = (-24532005699663287562841220165900860970783178382837057105287407886534297827720763106082552833292215991249424405161486609516668687101049032 : Int) * 1 * 60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) = N3.frac (-24532005699663287562841220165900860970783178382837057105287407886534297827720763106082552833292215991249424405161486609516668687101049032) (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2656815832605696542056247258157948383000304302975076389031712718492551556054482647930371767972234808216288904256877029271831281919239198278568493301871337890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (364967985087 : Int) * (5585438045372503618997432095843095966151095433020633973413460833297373139622680958228729020285326218110063610186356956048770028589755278081 : Int) * (2656815832605696542056247258157948383000304302975076389031712718492551556054482647930371767972234808216288904256877029271831281919239198278568493301871337890625 : Int) = (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047 : Int) * 1834055270465 * 1448601836264234658638928663197181922774669003778089687708757552169068107907056681968799343139066421731457971902749186144784453721459783105712890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) = N3.frac (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047) (2656815832605696542056247258157948383000304302975076389031712718492551556054482647930371767972234808216288904256877029271831281919239198278568493301871337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1834055270465 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-364967985087 : Int) * (-364967985087 : Int) * (3363758735120444301316225 : Int) = (133201630138464654397569 : Int) * 1834055270465 * 1834055270465 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) = N3.frac (133201630138464654397569) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082P07LogY ^ 2) = (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogY) := pow_two q11EdgeS005G002082P07LogY
  have hBridge39 : (q11EdgeS005G002082P07LogY ^ 2) = N3.frac (133201630138464654397569) (3363758735120444301316225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3363758735120444301316225 - (133201630138464654397569 : Int) * 1) * (3363758735120444301316225 : Int) = (3230557104981979646918656 : Int) * 1 * 3363758735120444301316225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2)) = N3.frac (3230557104981979646918656) (3363758735120444301316225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2656815832605696542056247258157948383000304302975076389031712718492551556054482647930371767972234808216288904256877029271831281919239198278568493301871337890625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3363758735120444301316225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2551608465565417600965513247830453069296625530223480544928407333225560442046917888527451715979257738494177978595580726102316752294263928428041758310400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3230557104981979646918656 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047 : Int) * 3363758735120444301316225 * (2551608465565417600965513247830453069296625530223480544928407333225560442046917888527451715979257738494177978595580726102316752294263928428041758310400000000000 : Int) = (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047 : Int) * 2656815832605696542056247258157948383000304302975076389031712718492551556054482647930371767972234808216288904256877029271831281919239198278568493301871337890625 * (3230557104981979646918656 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))) = N3.frac (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047) (2551608465565417600965513247830453069296625530223480544928407333225560442046917888527451715979257738494177978595580726102316752294263928428041758310400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2551608465565417600965513247830453069296625530223480544928407333225560442046917888527451715979257738494177978595580726102316752294263928428041758310400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047 : Int) * (1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000 : Int) = (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047 : Int) * 1 * 2551608465565417600965513247830453069296625530223480544928407333225560442046917888527451715979257738494177978595580726102316752294263928428041758310400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2)))) = N3.frac (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047) (1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G002082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G002082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((367271821345 : Int) * 1099511627776 - (734543642689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082P07LogUp - q11EdgeS005G002082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (734543642689 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (734543642689 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (734543642689 : Int) = (1 : Int) * 1099511627776 * (734543642689 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P07LogUp - q11EdgeS005G002082P07LogDown) / q11EdgeS005G002082P07LogDown) = N3.frac (1) (734543642689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (19647385184853715527434452008294488633584016582720800195948736465836815403761267741661378213040284586405170435185971590987838992665832248895921538990080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-24532005699663287562841220165900860970783178382837057105287407886534297827720763106082552833292215991249424405161486609516668687101049032 : Int) * 1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000 - (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047 : Int) * 60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125) * (19647385184853715527434452008294488633584016582720800195948736465836815403761267741661378213040284586405170435185971590987838992665832248895921538990080000000000 : Int) = (-7925204562643558900346600874659266856616034935127018933030672513728010213914442435873704139957732013203788596431202365341223530473779330020274967972297965216023 : Int) * 60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 * 1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) = N3.frac (-7925204562643558900346600874659266856616034935127018933030672513728010213914442435873704139957732013203788596431202365341223530473779330020274967972297965216023) (19647385184853715527434452008294488633584016582720800195948736465836815403761267741661378213040284586405170435185971590987838992665832248895921538990080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19647385184853715527434452008294488633584016582720800195948736465836815403761267741661378213040284586405170435185971590987838992665832248895921538990080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7925204562643558900346600874659266856616034935127018933030672513728010213914442435873704139957732013203788596431202365341223530473779330020274967972297965216023 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19647385184853715527434452008294488633584016582720800195948736465836815403761267741661378213040284586405170435185971590987838992665832248895921538990080000000000) * (959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 : Int) = (277994388848292671219955940069666803284427438508160749668549757498647177422677165213518727271940513642574527595591096170456049220705090287472567996668934450074813246757 : Int) * 19647385184853715527434452008294488633584016582720800195948736465836815403761267741661378213040284586405170435185971590987838992665832248895921538990080000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) + ((q11EdgeS005G002082P07LogK : Rat) * L2.lo)) = N3.frac (277994388848292671219955940069666803284427438508160749668549757498647177422677165213518727271940513642574527595591096170456049220705090287472567996668934450074813246757) (959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-24532005699663287562841220165900860970783178382837057105287407886534297827720763106082552833292215991249424405161486609516668687101049032 : Int) * 1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000 + (2038506069247874330178108327046958203266142854787388547372049527891934273058084992769781643010459059656123805007115706826066214239038367971645945978047 : Int) * 60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125) * (98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000 : Int) = (-39626022499287859837560357525867651917848611372649095027895526273344423774214334128423431813242287042408247795112945855610298801154699657289466172228014145460877 : Int) * 60817328239004493623608419135157847863440404407449028460363974354463699577612916871369717814731502442383928375726190977023131986767578125 * 1275804232782708800482756623915226534648312765111740272464203666612780221023458944263725857989628869247088989297790363051158376147131964214020879155200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) = N3.frac (-39626022499287859837560357525867651917848611372649095027895526273344423774214334128423431813242287042408247795112945855610298801154699657289466172228014145460877) (98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (734543642689 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-39626022499287859837560357525867651917848611372649095027895526273344423774214334128423431813242287042408247795112945855610298801154699657289466172228014145460877 : Int) * 734543642689 + (1 : Int) * 98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000) * (98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000 : Int) = (-39626022499154121118422247281151907306676380429739030382276322261300014685134523926155263369486920859117869355427322510125626601220253761958313146794414145460877 : Int) * 98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000 * 734543642689 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) + ((q11EdgeS005G002082P07LogUp - q11EdgeS005G002082P07LogDown) / q11EdgeS005G002082P07LogDown)) = N3.frac (-39626022499154121118422247281151907306676380429739030382276322261300014685134523926155263369486920859117869355427322510125626601220253761958313146794414145460877) (98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-39626022499154121118422247281151907306676380429739030382276322261300014685134523926155263369486920859117869355427322510125626601220253761958313146794414145460877 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000) * (959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 : Int) = (277994391915320731604809397277368908304358752042707006758832573809717884311519273959050381640305216236416134214672060423507972104734121011085857918840856733900180509403 : Int) * 98236925924268577637172260041472443167920082913604000979743682329184077018806338708306891065201422932025852175929857954939194963329161244479607694950400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) + ((q11EdgeS005G002082P07LogUp - q11EdgeS005G002082P07LogDown) / q11EdgeS005G002082P07LogDown)) + ((q11EdgeS005G002082P07LogK : Rat) * L2.hi)) = N3.frac (277994391915320731604809397277368908304358752042707006758832573809717884311519273959050381640305216236416134214672060423507972104734121011085857918840856733900180509403) (959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (318611208119 : Int) * 959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 ≤ (277994388848292671219955940069666803284427438508160749668549757498647177422677165213518727271940513642574527595591096170456049220705090287472567996668934450074813246757 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (277994388848292671219955940069666803284427438508160749668549757498647177422677165213518727271940513642574527595591096170456049220705090287472567996668934450074813246757 : Int) * 1099511627776 < ((318611208119 : Int)+1) * 959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) + ((q11EdgeS005G002082P07LogK : Rat) * L2.lo))) = N3.frac (318611208119) 1099511627776 := root129_rdn_cert (318611208119 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((318611211635 : Int)-1) * 959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 < (277994391915320731604809397277368908304358752042707006758832573809717884311519273959050381640305216236416134214672060423507972104734121011085857918840856733900180509403 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (277994391915320731604809397277368908304358752042707006758832573809717884311519273959050381640305216236416134214672060423507972104734121011085857918840856733900180509403 : Int) * 1099511627776 ≤ (318611211635 : Int) * 959344979729185328488010351967504327811719559703164072067809397745938252136780651448309483058607645820564962655565019091203075813761340278121168896000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) + ((q11EdgeS005G002082P07LogUp - q11EdgeS005G002082P07LogDown) / q11EdgeS005G002082P07LogDown)) + ((q11EdgeS005G002082P07LogK : Rat) * L2.hi))) = N3.frac (318611211635) 1099511627776 := root129_rup_cert (318611211635 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082P07LogPositive.lo = N3.frac (318611208119) (1099511627776) := by simp only [q11EdgeS005G002082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082P07LogPositive.hi = N3.frac (318611211635) (1099511627776) := by simp only [q11EdgeS005G002082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (318611208119 : Int) * 1099511627776 = (318611208119 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) + ((q11EdgeS005G002082P07LogK : Rat) * L2.lo))) = q11EdgeS005G002082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (318611211635 : Int) * 1099511627776 = (318611211635 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082P07LogY * q11EdgeS005G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P07LogY) * q11EdgeS005G002082P07LogP6) / ((1 : Rat) - (q11EdgeS005G002082P07LogY ^ 2))))) + ((q11EdgeS005G002082P07LogUp - q11EdgeS005G002082P07LogDown) / q11EdgeS005G002082P07LogDown)) + ((q11EdgeS005G002082P07LogK : Rat) * L2.hi))) = q11EdgeS005G002082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082P07LogValue : QI := ⟨((318611208119 : Rat) / 1099511627776), ((318611211635 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P07LogValue_exact : logI q11EdgeS005G002082P07LogArgument = q11EdgeS005G002082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P07LogArgument q11EdgeS005G002082P07LogK q11EdgeS005G002082P07LogPositive q11EdgeS005G002082P07LogValue q11EdgeS005G002082P07LogK_exact q11EdgeS005G002082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P07LogArgument = N3.frac (5082431630147769783100444495969119552169) (3803853406355864476269460815947437890625) := by simp only [q11EdgeS005G002082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3803853406355864476269460815947437890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3803853406355864476269460815947437890625 < (5082431630147769783100444495969119552169 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P07LogPositive.lo = N3.frac (318611208119) (1099511627776) := by simp only [q11EdgeS005G002082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P07LogPositive.hi = N3.frac (318611211635) (1099511627776) := by simp only [q11EdgeS005G002082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P07LogValue.lo = N3.frac (318611208119) (1099511627776) := by simp only [q11EdgeS005G002082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P07LogValue.hi = N3.frac (318611211635) (1099511627776) := by simp only [q11EdgeS005G002082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (318611208119 : Int) * 1099511627776 = (318611208119 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P07LogPositive.lo = q11EdgeS005G002082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (318611211635 : Int) * 1099511627776 = (318611211635 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P07LogPositive.hi = q11EdgeS005G002082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P07AtanMagnitude : Rat := ((21218733534911595763 : Rat) / 68060245204687500000)
def q11EdgeS005G002082P07AtanReduced : Rat := ((21218733534911595763 : Rat) / 68060245204687500000)
def q11EdgeS005G002082P07AtanRatio : Rat := ((16814688934958883052 : Rat) / 293459714353661595763)
def q11EdgeS005G002082P07AtanDown : Rat := ((15749986367 : Rat) / 274877906944)
def q11EdgeS005G002082P07AtanUp : Rat := ((62999945469 : Rat) / 1099511627776)
def q11EdgeS005G002082P07AtanIndex : Nat := 1
theorem q11EdgeS005G002082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P07AtanArgument = q11EdgeS005G002082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P07AtanArgument = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (68060245204687500000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 68060245204687500000 ≤ (21218733534911595763 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P07AtanMagnitude = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21218733534911595763 : Int) * 68060245204687500000 = (21218733534911595763 : Int) * 68060245204687500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P07AtanArgument = q11EdgeS005G002082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P07AtanMagnitude = q11EdgeS005G002082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P07AtanMagnitude = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (68060245204687500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (21218733534911595763 : Int) * 1 ≤ (1 : Int) * 68060245204687500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P07AtanReduced = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21218733534911595763 : Int) * 68060245204687500000 = (21218733534911595763 : Int) * 68060245204687500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P07AtanMagnitude = q11EdgeS005G002082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P07AtanIndex_exact : atIdx q11EdgeS005G002082P07AtanReduced = q11EdgeS005G002082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P07AtanReduced = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (68060245204687500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 68060245204687500000 ≤ (21218733534911595763 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (68060245204687500000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (21218733534911595763 : Int) * 8 < (3 : Int) * 68060245204687500000 := by decide +kernel
  have hBridge25 : q11EdgeS005G002082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G002082P07AtanIndex]
theorem q11EdgeS005G002082P07AtanRatio_exact : (q11EdgeS005G002082P07AtanReduced - (q11EdgeS005G002082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P07AtanReduced * ((q11EdgeS005G002082P07AtanIndex : Rat) / 4)) = q11EdgeS005G002082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P07AtanReduced = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G002082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G002082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((21218733534911595763 : Int) * 4 - (1 : Int) * 68060245204687500000) * (68060245204687500000 : Int) = (4203672233739720763 : Int) * 68060245204687500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P07AtanReduced - ((q11EdgeS005G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4203672233739720763) (68060245204687500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21218733534911595763 : Int) * (1 : Int) * (272240980818750000000 : Int) = (21218733534911595763 : Int) * 68060245204687500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P07AtanReduced * ((q11EdgeS005G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (21218733534911595763) (272240980818750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 272240980818750000000 + (21218733534911595763 : Int) * 1) * (272240980818750000000 : Int) = (293459714353661595763 : Int) * 1 * 272240980818750000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P07AtanReduced * ((q11EdgeS005G002082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (293459714353661595763) (272240980818750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (68060245204687500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (293459714353661595763 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (293459714353661595763 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4203672233739720763 : Int) * 272240980818750000000 * (293459714353661595763 : Int) = (16814688934958883052 : Int) * 68060245204687500000 * (293459714353661595763 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P07AtanReduced - ((q11EdgeS005G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P07AtanReduced * ((q11EdgeS005G002082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16814688934958883052) (293459714353661595763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P07AtanRatio = N3.frac (16814688934958883052) (293459714353661595763) := by simp only [q11EdgeS005G002082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (293459714353661595763 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (293459714353661595763 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (16814688934958883052 : Int) * 293459714353661595763 = (16814688934958883052 : Int) * 293459714353661595763 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P07AtanReduced - ((q11EdgeS005G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P07AtanReduced * ((q11EdgeS005G002082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P07AtanDown_exact : rdn q11EdgeS005G002082P07AtanRatio = q11EdgeS005G002082P07AtanDown := by
  have hBridge1 : q11EdgeS005G002082P07AtanRatio = N3.frac (16814688934958883052) (293459714353661595763) := by simp only [q11EdgeS005G002082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (293459714353661595763 : Nat) := by decide +kernel
  have hInt3 : (62999945468 : Int) * 293459714353661595763 ≤ (16814688934958883052 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16814688934958883052 : Int) * 1099511627776 < ((62999945468 : Int)+1) * 293459714353661595763 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P07AtanRatio) = N3.frac (62999945468) 1099511627776 := root129_rdn_cert (62999945468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62999945468 : Int) * 274877906944 = (15749986367 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P07AtanRatio) = q11EdgeS005G002082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P07AtanUp_exact : rup q11EdgeS005G002082P07AtanRatio = q11EdgeS005G002082P07AtanUp := by
  have hBridge1 : q11EdgeS005G002082P07AtanRatio = N3.frac (16814688934958883052) (293459714353661595763) := by simp only [q11EdgeS005G002082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (293459714353661595763 : Nat) := by decide +kernel
  have hInt3 : ((62999945469 : Int)-1) * 293459714353661595763 < (16814688934958883052 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16814688934958883052 : Int) * 1099511627776 ≤ (62999945469 : Int) * 293459714353661595763 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P07AtanRatio) = N3.frac (62999945469) 1099511627776 := root129_rup_cert (62999945469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P07AtanUp = N3.frac (62999945469) (1099511627776) := by simp only [q11EdgeS005G002082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62999945469 : Int) * 1099511627776 = (62999945469 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P07AtanRatio) = q11EdgeS005G002082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P07AtanH0 : Rat := ((8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G002082P07AtanH1 : Rat := ((37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G002082P07AtanH2 : Rat := ((298232662755087680756493759591406003666938080282109860144670008631818053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G002082P07AtanH3 : Rat := ((563750748913913298447668467872193934490691584319 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G002082P07AtanH4 : Rat := ((828903942350011384882295 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G002082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P07AtanP1 : Rat := ((248062070560685858689 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G002082P07AtanP2 : Rat := ((61534790850854689766610284593821276798721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G002082P07AtanP3 : Rat := ((15264447629981762660172646740987003551039054778159236901936769 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G002082P07AtanP4 : Rat := ((3786530485058430034560728846476687282928254036516995761981942072391223413947235841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G002082P07AtanP5 : Rat := ((939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G002082P07AtanP6 : Rat := ((233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G002082P07AtanH6_exact : hsum (-q11EdgeS005G002082P07AtanDown ^ 2) 6 0 = q11EdgeS005G002082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge8 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (-248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P07AtanH5_exact : hsum (-q11EdgeS005G002082P07AtanDown ^ 2) 5 1 = q11EdgeS005G002082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge8 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (-248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-248062070560685858689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH6)) = q11EdgeS005G002082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P07AtanDown ^ 2) 5 0 q11EdgeS005G002082P07AtanH6 q11EdgeS005G002082P07AtanH5 q11EdgeS005G002082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5ad03e80594caf3 : q11EdgeS005G002082P07AtanH4 = N3.frac (828903942350011384882295) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanH4_exact : hsum (-q11EdgeS005G002082P07AtanDown ^ 2) 4 2 = q11EdgeS005G002082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge8 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (-248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P07AtanH4 = N3.frac (828903942350011384882295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d5ad03e80594caf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-248062070560685858689 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-248062070560685858689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH5) = N3.frac (-248062070560685858689) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-248062070560685858689 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828903942350011384882295 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH5)) = N3.frac (828903942350011384882295) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828903942350011384882295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828903942350011384882295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH5)) = q11EdgeS005G002082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P07AtanDown ^ 2) 4 1 q11EdgeS005G002082P07AtanH5 q11EdgeS005G002082P07AtanH4 q11EdgeS005G002082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d4aee8d7d3490ca5 : q11EdgeS005G002082P07AtanH3 = N3.frac (563750748913913298447668467872193934490691584319) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanH3_exact : hsum (-q11EdgeS005G002082P07AtanDown ^ 2) 3 3 = q11EdgeS005G002082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge8 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (-248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P07AtanH3 = N3.frac (563750748913913298447668467872193934490691584319) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d4aee8d7d3490ca5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P07AtanH4 = N3.frac (828903942350011384882295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d5ad03e80594caf3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-248062070560685858689 : Int) * (828903942350011384882295 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-205619628235259207344682289972305645268011255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH4) = N3.frac (-205619628235259207344682289972305645268011255) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-205619628235259207344682289972305645268011255 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563750748913913298447668467872193934490691584319 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH4)) = N3.frac (563750748913913298447668467872193934490691584319) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563750748913913298447668467872193934490691584319 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563750748913913298447668467872193934490691584319 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH4)) = q11EdgeS005G002082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P07AtanDown ^ 2) 3 2 q11EdgeS005G002082P07AtanH4 q11EdgeS005G002082P07AtanH3 q11EdgeS005G002082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad4321ac1e04bd44 : q11EdgeS005G002082P07AtanH2 = N3.frac (298232662755087680756493759591406003666938080282109860144670008631818053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanH2_exact : hsum (-q11EdgeS005G002082P07AtanDown ^ 2) 2 4 = q11EdgeS005G002082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge8 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (-248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P07AtanH2 = N3.frac (298232662755087680756493759591406003666938080282109860144670008631818053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ad4321ac1e04bd44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P07AtanH3 = N3.frac (563750748913913298447668467872193934490691584319) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d4aee8d7d3490ca5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-248062070560685858689 : Int) * (563750748913913298447668467872193934490691584319 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-139845178055722657354820738693532248470115415004001505161364362297791 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH3) = N3.frac (-139845178055722657354820738693532248470115415004001505161364362297791) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-139845178055722657354820738693532248470115415004001505161364362297791 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298232662755087680756493759591406003666938080282109860144670008631818053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH3)) = N3.frac (298232662755087680756493759591406003666938080282109860144670008631818053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298232662755087680756493759591406003666938080282109860144670008631818053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298232662755087680756493759591406003666938080282109860144670008631818053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH3)) = q11EdgeS005G002082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P07AtanDown ^ 2) 2 3 q11EdgeS005G002082P07AtanH3 q11EdgeS005G002082P07AtanH2 q11EdgeS005G002082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_235dc44434956184 : q11EdgeS005G002082P07AtanH1 = N3.frac (37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanH1_exact : hsum (-q11EdgeS005G002082P07AtanDown ^ 2) 1 5 = q11EdgeS005G002082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge8 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (-248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P07AtanH1 = N3.frac (37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_235dc44434956184
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P07AtanH2 = N3.frac (298232662755087680756493759591406003666938080282109860144670008631818053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ad4321ac1e04bd44
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-248062070560685858689 : Int) * (298232662755087680756493759591406003666938080282109860144670008631818053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-73980211831853789725898292734766732189425655707433416177265328107974655646825657093517112517 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH2) = N3.frac (-73980211831853789725898292734766732189425655707433416177265328107974655646825657093517112517) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-73980211831853789725898292734766732189425655707433416177265328107974655646825657093517112517 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH2)) = N3.frac (37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH2)) = q11EdgeS005G002082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P07AtanDown ^ 2) 1 4 q11EdgeS005G002082P07AtanH2 q11EdgeS005G002082P07AtanH1 q11EdgeS005G002082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_903fb47a663e53f9 : q11EdgeS005G002082P07AtanH0 = N3.frac (8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanH0_exact : hsum (-q11EdgeS005G002082P07AtanDown ^ 2) 0 6 = q11EdgeS005G002082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge8 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (-248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P07AtanH0 = N3.frac (8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_903fb47a663e53f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P07AtanH1 = N3.frac (37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_235dc44434956184
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-248062070560685858689 : Int) * (37570444630829449084514978029070541684041710259239068495578610175960991763979636673175666395963 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9319802287009155966028529658155844135476058081918374400678613803151928302635622163950848687821755189170316538072507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH1) = N3.frac (-9319802287009155966028529658155844135476058081918374400678613803151928302635622163950848687821755189170316538072507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9319802287009155966028529658155844135476058081918374400678613803151928302635622163950848687821755189170316538072507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH1)) = N3.frac (8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P07AtanDown ^ 2)) * q11EdgeS005G002082P07AtanH1)) = q11EdgeS005G002082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P07AtanDown ^ 2) 0 5 q11EdgeS005G002082P07AtanH1 q11EdgeS005G002082P07AtanH0 q11EdgeS005G002082P07AtanH1_exact hBridge33
theorem q11EdgeS005G002082P07AtanP0_exact : (q11EdgeS005G002082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6cced94bdc57f510 : q11EdgeS005G002082P07AtanP1 = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanP1_exact : (q11EdgeS005G002082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P07AtanP1 = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6cced94bdc57f510
  have hBridge2 : q11EdgeS005G002082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge10 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (248062070560685858689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P07AtanP0 * (q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248062070560685858689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (248062070560685858689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P07AtanP0 * (q11EdgeS005G002082P07AtanDown ^ 2)) = q11EdgeS005G002082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07AtanDown ^ 2) 0 q11EdgeS005G002082P07AtanP0 q11EdgeS005G002082P07AtanP1 q11EdgeS005G002082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e4eb3b937f17f4cc : q11EdgeS005G002082P07AtanP2 = N3.frac (61534790850854689766610284593821276798721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanP2_exact : (q11EdgeS005G002082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P07AtanP2 = N3.frac (61534790850854689766610284593821276798721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e4eb3b937f17f4cc
  have hBridge2 : q11EdgeS005G002082P07AtanP1 = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6cced94bdc57f510
  have hBridge3 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge10 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (248062070560685858689 : Int) * (248062070560685858689 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (61534790850854689766610284593821276798721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P07AtanP1 * (q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (61534790850854689766610284593821276798721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61534790850854689766610284593821276798721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (61534790850854689766610284593821276798721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P07AtanP1 * (q11EdgeS005G002082P07AtanDown ^ 2)) = q11EdgeS005G002082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07AtanDown ^ 2) 1 q11EdgeS005G002082P07AtanP1 q11EdgeS005G002082P07AtanP2 q11EdgeS005G002082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ee93baaa94657493 : q11EdgeS005G002082P07AtanP3 = N3.frac (15264447629981762660172646740987003551039054778159236901936769) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanP3_exact : (q11EdgeS005G002082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P07AtanP3 = N3.frac (15264447629981762660172646740987003551039054778159236901936769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ee93baaa94657493
  have hBridge2 : q11EdgeS005G002082P07AtanP2 = N3.frac (61534790850854689766610284593821276798721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e4eb3b937f17f4cc
  have hBridge3 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge10 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61534790850854689766610284593821276798721 : Int) * (248062070560685858689 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (15264447629981762660172646740987003551039054778159236901936769 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P07AtanP2 * (q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (15264447629981762660172646740987003551039054778159236901936769) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15264447629981762660172646740987003551039054778159236901936769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (15264447629981762660172646740987003551039054778159236901936769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P07AtanP2 * (q11EdgeS005G002082P07AtanDown ^ 2)) = q11EdgeS005G002082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07AtanDown ^ 2) 2 q11EdgeS005G002082P07AtanP2 q11EdgeS005G002082P07AtanP3 q11EdgeS005G002082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0dcebfc208231ed2 : q11EdgeS005G002082P07AtanP4 = N3.frac (3786530485058430034560728846476687282928254036516995761981942072391223413947235841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanP4_exact : (q11EdgeS005G002082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P07AtanP4 = N3.frac (3786530485058430034560728846476687282928254036516995761981942072391223413947235841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0dcebfc208231ed2
  have hBridge2 : q11EdgeS005G002082P07AtanP3 = N3.frac (15264447629981762660172646740987003551039054778159236901936769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ee93baaa94657493
  have hBridge3 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge10 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15264447629981762660172646740987003551039054778159236901936769 : Int) * (248062070560685858689 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3786530485058430034560728846476687282928254036516995761981942072391223413947235841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P07AtanP3 * (q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (3786530485058430034560728846476687282928254036516995761981942072391223413947235841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3786530485058430034560728846476687282928254036516995761981942072391223413947235841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3786530485058430034560728846476687282928254036516995761981942072391223413947235841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P07AtanP3 * (q11EdgeS005G002082P07AtanDown ^ 2)) = q11EdgeS005G002082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07AtanDown ^ 2) 3 q11EdgeS005G002082P07AtanP3 q11EdgeS005G002082P07AtanP4 q11EdgeS005G002082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b1bf74cd369e3a7f : q11EdgeS005G002082P07AtanP5 = N3.frac (939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanP5_exact : (q11EdgeS005G002082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P07AtanP5 = N3.frac (939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b1bf74cd369e3a7f
  have hBridge2 : q11EdgeS005G002082P07AtanP4 = N3.frac (3786530485058430034560728846476687282928254036516995761981942072391223413947235841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0dcebfc208231ed2
  have hBridge3 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge10 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3786530485058430034560728846476687282928254036516995761981942072391223413947235841 : Int) * (248062070560685858689 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P07AtanP4 * (q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P07AtanP4 * (q11EdgeS005G002082P07AtanDown ^ 2)) = q11EdgeS005G002082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07AtanDown ^ 2) 4 q11EdgeS005G002082P07AtanP4 q11EdgeS005G002082P07AtanP5 q11EdgeS005G002082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41ba16d6c70ad3e0 : q11EdgeS005G002082P07AtanP6 = N3.frac (233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanP6_exact : (q11EdgeS005G002082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P07AtanP6 = N3.frac (233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_41ba16d6c70ad3e0
  have hBridge2 : q11EdgeS005G002082P07AtanP5 = N3.frac (939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b1bf74cd369e3a7f
  have hBridge3 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15749986367 : Int) * (15749986367 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (248062070560685858689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P07AtanDown ^ 2) = (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanDown) := pow_two q11EdgeS005G002082P07AtanDown
  have hBridge10 : (q11EdgeS005G002082P07AtanDown ^ 2) = N3.frac (248062070560685858689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (939294592364752321790367466631629454350332219233015963742529984646875781266747492892898896449082072449 : Int) * (248062070560685858689 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P07AtanP5 * (q11EdgeS005G002082P07AtanDown ^ 2)) = N3.frac (233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P07AtanP5 * (q11EdgeS005G002082P07AtanDown ^ 2)) = q11EdgeS005G002082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P07AtanDown ^ 2) 5 q11EdgeS005G002082P07AtanP5 q11EdgeS005G002082P07AtanP6 q11EdgeS005G002082P07AtanP5_exact hBridge19
def q11EdgeS005G002082P07AtanSeries : QI := ⟨((131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593 : Rat) / (45045 * 2 ^ 494)), ((131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G002082P07AtanShifted : QI := ⟨((66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G002082P07AtanPositive : QI := ⟨((66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G002082P07AtanValue : QI := ⟨((332288025127 : Rat) / 1099511627776), ((332288025129 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_72dd0663bad88653 : q11EdgeS005G002082P07AtanSeries.lo = N3.frac (131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c2e9b17d1c58863 : q11EdgeS005G002082P07AtanSeries.hi = N3.frac (131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanSeries_exact : atser q11EdgeS005G002082P07AtanRatio = q11EdgeS005G002082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P07AtanRatio q11EdgeS005G002082P07AtanDown q11EdgeS005G002082P07AtanUp q11EdgeS005G002082P07AtanH0 q11EdgeS005G002082P07AtanP6 q11EdgeS005G002082P07AtanSeries
    q11EdgeS005G002082P07AtanDown_exact q11EdgeS005G002082P07AtanUp_exact q11EdgeS005G002082P07AtanH0_exact q11EdgeS005G002082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P07AtanDown = N3.frac (15749986367) (274877906944) := by simp only [q11EdgeS005G002082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P07AtanUp = N3.frac (62999945469) (1099511627776) := by simp only [q11EdgeS005G002082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P07AtanH0 = N3.frac (8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_903fb47a663e53f9
  have hBridge7 : q11EdgeS005G002082P07AtanP6 = N3.frac (233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_41ba16d6c70ad3e0
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (15749986367 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15749986367 : Int) * (8523677164619670248443151092029195520527104977678254919626873676553812192837229050870451187135692788273015057612747333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (134247799139469021153015132673980991814279372052410354296473941132553709579064732601265955680526127194400204631386490060165609211 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanH0) = N3.frac (134247799139469021153015132673980991814279372052410354296473941132553709579064732601265955680526127194400204631386490060165609211) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15749986367 : Int) * (233003361448455851062590038473136558796318630550316299282103491638797539884960139114986846768667890957602984186903274159361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3669799766278353027437175569661906296771312360955591421231021880394159741461260939399466281990837285332889575942243147957599135431487 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanP6) = N3.frac (3669799766278353027437175569661906296771312360955591421231021880394159741461260939399466281990837285332889575942243147957599135431487) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3669799766278353027437175569661906296771312360955591421231021880394159741461260939399466281990837285332889575942243147957599135431487 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3669799766278353027437175569661906296771312360955591421231021880394159741461260939399466281990837285332889575942243147957599135431487 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanP6) / (13 : Rat)) = N3.frac (3669799766278353027437175569661906296771312360955591421231021880394159741461260939399466281990837285332889575942243147957599135431487) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((134247799139469021153015132673980991814279372052410354296473941132553709579064732601265955680526127194400204631386490060165609211 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3669799766278353027437175569661906296771312360955591421231021880394159741461260939399466281990837285332889575942243147957599135431487 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanH0) - ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanP6) / (13 : Rat))) = N3.frac (131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((134247799139469021153015132673980991814279372052410354296473941132553709579064732601265955680526127194400204631386490060165609211 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3669799766278353027437175569661906296771312360955591421231021880394159741461260939399466281990837285332889575942243147957599135431487 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (131865199867490952902027636692584385062327244433159011176570005908613679732432959937871116787835050559763874052707516776166158267642116771942629428504503 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanH0) + ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanP6) / (13 : Rat))) = N3.frac (131865199867490952902027636692584385062327244433159011176570005908613679732432959937871116787835050559763874052707516776166158267642116771942629428504503) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((62999945469 : Int) * 274877906944 - (15749986367 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082P07AtanUp - q11EdgeS005G002082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((131865199867490952902027636692584385062327244433159011176570005908613679732432959937871116787835050559763874052707516776166158267642116771942629428504503 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanH0) + ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P07AtanUp - q11EdgeS005G002082P07AtanDown)) = N3.frac (131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082P07AtanSeries.lo = N3.frac (131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_72dd0663bad88653
  have hBridge52 : q11EdgeS005G002082P07AtanSeries.hi = N3.frac (131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c2e9b17d1c58863
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanH0) - ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanP6) / (13 : Rat))) = q11EdgeS005G002082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanH0) + ((q11EdgeS005G002082P07AtanDown * q11EdgeS005G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P07AtanUp - q11EdgeS005G002082P07AtanDown)) = q11EdgeS005G002082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_830ad28ce4d97bb5 : q11EdgeS005G002082P07AtanShifted.lo = N3.frac (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0780b46631f23f0c : q11EdgeS005G002082P07AtanShifted.hi = N3.frac (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanShifted_exact : atanS q11EdgeS005G002082P07AtanReduced = q11EdgeS005G002082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P07AtanReduced q11EdgeS005G002082P07AtanRatio q11EdgeS005G002082P07AtanIndex q11EdgeS005G002082P07AtanSeries q11EdgeS005G002082P07AtanShifted
    q11EdgeS005G002082P07AtanIndex_exact q11EdgeS005G002082P07AtanRatio_exact q11EdgeS005G002082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P07AtanSeries.lo = N3.frac (131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_72dd0663bad88653
  have hBridge9 : q11EdgeS005G002082P07AtanSeries.hi = N3.frac (131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c2e9b17d1c58863
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (131865199867490927470315256383597904922700546676148374551375344486365130601451328806344108461296740521462539856205129419241396987897101425780620888299593 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G002082P07AtanSeries.lo) = N3.frac (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (131865199869586341723524955885211219681611414945156436782468261398237982197846841328787469393033660216045568760591327834454430906683145004285730047993783 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G002082P07AtanSeries.hi) = N3.frac (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P07AtanShifted.lo = N3.frac (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_830ad28ce4d97bb5
  have hBridge21 : q11EdgeS005G002082P07AtanShifted.hi = N3.frac (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0780b46631f23f0c
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G002082P07AtanSeries.lo) = q11EdgeS005G002082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G002082P07AtanSeries.hi) = q11EdgeS005G002082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ab6c2a14e8a88f1a : q11EdgeS005G002082P07AtanPositive.lo = N3.frac (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ba0222cba54038e : q11EdgeS005G002082P07AtanPositive.hi = N3.frac (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P07AtanPositive_exact : atanP q11EdgeS005G002082P07AtanMagnitude = q11EdgeS005G002082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P07AtanMagnitude q11EdgeS005G002082P07AtanReduced q11EdgeS005G002082P07AtanShifted q11EdgeS005G002082P07AtanPositive
    q11EdgeS005G002082P07AtanReduced_exact q11EdgeS005G002082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P07AtanMagnitude = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (68060245204687500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (21218733534911595763 : Int) * 1 ≤ (1 : Int) * 68060245204687500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P07AtanShifted.lo = N3.frac (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_830ad28ce4d97bb5
  have hBridge10 : q11EdgeS005G002082P07AtanShifted.hi = N3.frac (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0780b46631f23f0c
  have hBridge11 : q11EdgeS005G002082P07AtanPositive.lo = N3.frac (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab6c2a14e8a88f1a
  have hBridge12 : q11EdgeS005G002082P07AtanPositive.hi = N3.frac (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ba0222cba54038e
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082P07AtanShifted.lo = q11EdgeS005G002082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082P07AtanShifted.hi = q11EdgeS005G002082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082P07AtanValue_exact : atanI q11EdgeS005G002082P07AtanArgument = q11EdgeS005G002082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P07AtanArgument q11EdgeS005G002082P07AtanMagnitude q11EdgeS005G002082P07AtanPositive q11EdgeS005G002082P07AtanValue
    q11EdgeS005G002082P07AtanMagnitude_exact q11EdgeS005G002082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P07AtanArgument = N3.frac (21218733534911595763) (68060245204687500000) := by simp only [q11EdgeS005G002082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (68060245204687500000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 68060245204687500000 ≤ (21218733534911595763 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P07AtanPositive.lo = N3.frac (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab6c2a14e8a88f1a
  have hBridge10 : q11EdgeS005G002082P07AtanPositive.hi = N3.frac (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ba0222cba54038e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (332288025127 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95203460289382804370200117351783385161182355086618874282878582568365533110046522676456722242135295984541793135459291412284329184673133798242739306549596412719415689216 rfl
  have hInt13 : (66401730858749775752242550110320727497453000085927189909586735963027896831856177664125298592822327806538633634080679830784580024546429197467104293826813780799556840441 : Int) * 1099511627776 < ((332288025127 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124513982599654492602587456423268452717638900126418040545950675629017076226104012258417009652388135016855713290109085663224192791066773719916387221450403587280584310783 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P07AtanPositive.lo) = N3.frac (332288025127) 1099511627776 := root129_rdn_cert (332288025127 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((332288025129 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95206127480870660421192286320953372722046757126477030543315535684831277833210439565010559770353618836453057573171127820883461674956435424644416717139279388302662172671 rfl
  have hInt17 : (66401730858949610028233752297812108018571318865699284383445128148429637813574870623654692196250423372428033360022035959374921759693903420576509586192732797190855562247 : Int) * 1099511627776 ≤ (332288025129 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124511315408166636551595287454098465156774498086559884285513722512551331502940095369863172124169812164944448852397249254625060300783472093514709810860720611697337827328 rfl
  have hBridge18 : (rup q11EdgeS005G002082P07AtanPositive.hi) = N3.frac (332288025129) 1099511627776 := root129_rup_cert (332288025129 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P07AtanValue.lo = N3.frac (332288025127) (1099511627776) := by simp only [q11EdgeS005G002082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P07AtanValue.hi = N3.frac (332288025129) (1099511627776) := by simp only [q11EdgeS005G002082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (332288025127 : Int) * 1099511627776 = (332288025127 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P07AtanPositive.lo) = q11EdgeS005G002082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (332288025129 : Int) * 1099511627776 = (332288025129 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P07AtanPositive.hi) = q11EdgeS005G002082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P07 : EV := ⟨⟨((43220213079 : Rat) / 1099511627776), ((43220213687 : Rat) / 1099511627776)⟩, ⟨((318611208119 : Rat) / 2199023255552), ((318611211635 : Rat) / 2199023255552)⟩, ⟨((332288025127 : Rat) / 1099511627776), ((332288025129 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082P07AtU_exact : edge q11EdgeS005G002082P07U q11EdgeS005G002082Y = q11EdgeS005G002082P07 := by
  refine q11Edge082_exact q11EdgeS005G002082P07U q11EdgeS005G002082Y q11EdgeS005G002082P07LogArgument q11EdgeS005G002082P07AtanArgument q11EdgeS005G002082P07LogValue q11EdgeS005G002082P07AtanValue q11EdgeS005G002082P07
    q11EdgeS005G002082P07LogArgument_exact q11EdgeS005G002082P07AtanArgument_exact q11EdgeS005G002082P07LogValue_exact q11EdgeS005G002082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P07U = N3.frac (21218733534911595763) (61675387362835950625) := by simp only [q11EdgeS005G002082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (61675387362835950625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 61675387362835950625 ≤ (21218733534911595763 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P07LogValue.lo = N3.frac (318611208119) (1099511627776) := by simp only [q11EdgeS005G002082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P07LogValue.hi = N3.frac (318611211635) (1099511627776) := by simp only [q11EdgeS005G002082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (318611208119 : Int) * (2199023255552 : Int) = (318611208119 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.lo) = N3.frac (318611208119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (318611211635 : Int) * (2199023255552 : Int) = (318611211635 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.hi) = N3.frac (318611211635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P07AtanValue.lo = N3.frac (332288025127) (1099511627776) := by simp only [q11EdgeS005G002082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P07AtanValue.hi = N3.frac (332288025129) (1099511627776) := by simp only [q11EdgeS005G002082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((318611208119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880412047433 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1880412047433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (61675387362835950625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (21218733534911595763 : Int) * (-1880412047433 : Int) * (135625611106054191998692229120000 : Int) = (-39899962170318371373356077826379 : Int) * 61675387362835950625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.lo) - (1 : Rat))) = N3.frac (-39899962170318371373356077826379) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (332288025127 : Int) * (3390640277651354799967305728 : Int) = (1130780223436249062909140625 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P07AtanValue.lo) = N3.frac (1130780223436249062909140625) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-39899962170318371373356077826379 : Int) * 3390640277651354799967305728 + (1130780223436249062909140625 : Int) * 135625611106054191998692229120000) * (135625611106054191998692229120000 : Int) = (5331246767131591143009547173621 : Int) * 135625611106054191998692229120000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P07AtanValue.lo)) = N3.frac (5331246767131591143009547173621) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((318611211635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880412043917 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1880412043917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (61675387362835950625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (527726113253129151745884160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (21218733534911595763 : Int) * (-1880412043917 : Int) * (527726113253129151745884160000 : Int) = (-155252770800440872624929599703 : Int) * 61675387362835950625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.hi) - (1 : Rat))) = N3.frac (-155252770800440872624929599703) (527726113253129151745884160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (332288025129 : Int) * (3390640277651354799967305728 : Int) = (1130780223443055087429609375 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P07AtanValue.hi) = N3.frac (1130780223443055087429609375) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (527726113253129151745884160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-155252770800440872624929599703 : Int) * 3390640277651354799967305728 + (1130780223443055087429609375 : Int) * 527726113253129151745884160000) * (135625611106054191998692229120000 : Int) = (5331246842008899232577467876329 : Int) * 527726113253129151745884160000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P07AtanValue.hi)) = N3.frac (5331246842008899232577467876329) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (135625611106054191998692229120000 : Nat) := by decide +kernel
  have hInt79 : (43220213079 : Int) * 135625611106054191998692229120000 ≤ (5331246767131591143009547173621 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5331246767131591143009547173621 : Int) * 1099511627776 < ((43220213079 : Int)+1) * 135625611106054191998692229120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P07AtanValue.lo))) = N3.frac (43220213079) 1099511627776 := root129_rdn_cert (43220213079 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (135625611106054191998692229120000 : Nat) := by decide +kernel
  have hInt83 : ((43220213687 : Int)-1) * 135625611106054191998692229120000 < (5331246842008899232577467876329 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5331246842008899232577467876329 : Int) * 1099511627776 ≤ (43220213687 : Int) * 135625611106054191998692229120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P07AtanValue.hi))) = N3.frac (43220213687) 1099511627776 := root129_rup_cert (43220213687 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P07.g.lo = N3.frac (43220213079) (1099511627776) := by simp only [q11EdgeS005G002082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (43220213079 : Int) * 1099511627776 = (43220213079 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P07AtanValue.lo))) = q11EdgeS005G002082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P07.g.hi = N3.frac (43220213687) (1099511627776) := by simp only [q11EdgeS005G002082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (43220213687 : Int) * 1099511627776 = (43220213687 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P07AtanValue.hi))) = q11EdgeS005G002082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P07.l.lo = N3.frac (318611208119) (2199023255552) := by simp only [q11EdgeS005G002082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (318611208119 : Int) * 2199023255552 = (318611208119 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.lo) = q11EdgeS005G002082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P07.l.hi = N3.frac (318611211635) (2199023255552) := by simp only [q11EdgeS005G002082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (318611211635 : Int) * 2199023255552 = (318611211635 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P07LogValue.hi) = q11EdgeS005G002082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P07.a.lo = N3.frac (332288025127) (1099511627776) := by simp only [q11EdgeS005G002082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (332288025127 : Int) * 1099511627776 = (332288025127 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P07AtanValue.lo = q11EdgeS005G002082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P07.a.hi = N3.frac (332288025129) (1099511627776) := by simp only [q11EdgeS005G002082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (332288025129 : Int) * 1099511627776 = (332288025129 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P07AtanValue.hi = q11EdgeS005G002082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P07_exact : edge (q11EdgeS005G002082X - pinnedEdge 7) q11EdgeS005G002082Y = q11EdgeS005G002082P07 := by
  rw [q11EdgeS005G002082P07U_exact]
  exact q11EdgeS005G002082P07AtU_exact

end Li2Lean.P0.Q11Data
end
