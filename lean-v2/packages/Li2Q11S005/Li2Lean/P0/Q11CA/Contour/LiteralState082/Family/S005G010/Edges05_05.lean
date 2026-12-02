/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G010.Coordinates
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

def q11EdgeS005G010082P05U : Rat := ((550499143903826113453 : Rat) / 5697425727756704922500)
def q11EdgeS005G010082P05LogArgument : Rat := ((42222099954761186161776321184917555227583209 : Rat) / 32460659923304018715970684654735731006250000)
def q11EdgeS005G010082P05AtanArgument : Rat := ((550499143903826113453 : Rat) / 6474492308075000000000)
theorem q11EdgeS005G010082P05U_exact : q11EdgeS005G010082X - pinnedEdge 5 = q11EdgeS005G010082P05U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (28 : Int) * 11394851455513409845000) * (5697425727756704922500 : Int) = (550499143903826113453 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 5) = N3.frac (550499143903826113453) (5697425727756704922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P05U = N3.frac (550499143903826113453) (5697425727756704922500) := by simp only [q11EdgeS005G010082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (550499143903826113453 : Int) * 5697425727756704922500 = (550499143903826113453 : Int) * 5697425727756704922500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 5) = q11EdgeS005G010082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P05LogArgument_exact : q11EdgeS005G010082P05U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P05LogArgument := by
  have hBridge1 : q11EdgeS005G010082P05U = N3.frac (550499143903826113453) (5697425727756704922500) := by simp only [q11EdgeS005G010082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (550499143903826113453 : Int) * (550499143903826113453 : Int) * (32460659923304018715970684654735731006250000 : Int) = (303049307438845451570696184917555227583209 : Int) * 5697425727756704922500 * 5697425727756704922500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P05U * q11EdgeS005G010082P05U) = N3.frac (303049307438845451570696184917555227583209) (32460659923304018715970684654735731006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05U ^ 2) = (q11EdgeS005G010082P05U * q11EdgeS005G010082P05U) := pow_two q11EdgeS005G010082P05U
  have hBridge8 : (q11EdgeS005G010082P05U ^ 2) = N3.frac (303049307438845451570696184917555227583209) (32460659923304018715970684654735731006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2589796923230000000 : Int) * (2589796923230000000 : Int) * (5193705587728642994555309544757716961 : Int) = (6707048103571574513632900000000000000 : Int) * 2278970291102681969 * 2278970291102681969 := by decide +kernel
  have hBridge14 : (q11EdgeS005G010082Y * q11EdgeS005G010082Y) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G010082Y ^ 2) = (q11EdgeS005G010082Y * q11EdgeS005G010082Y) := pow_two q11EdgeS005G010082Y
  have hBridge16 : (q11EdgeS005G010082Y ^ 2) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := hBridge15.trans hBridge14
  have hInt17 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((303049307438845451570696184917555227583209 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 32460659923304018715970684654735731006250000) * (32460659923304018715970684654735731006250000 : Int) = (42222099954761186161776321184917555227583209 : Int) * 32460659923304018715970684654735731006250000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P05U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P05LogArgument = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42222099954761186161776321184917555227583209 : Int) * 32460659923304018715970684654735731006250000 = (42222099954761186161776321184917555227583209 : Int) * 32460659923304018715970684654735731006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P05U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P05AtanArgument_exact : q11EdgeS005G010082P05U / q11EdgeS005G010082Y = q11EdgeS005G010082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P05U = N3.frac (550499143903826113453) (5697425727756704922500) := by simp only [q11EdgeS005G010082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (550499143903826113453 : Int) * 2278970291102681969 * (6474492308075000000000 : Int) = (550499143903826113453 : Int) * 5697425727756704922500 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P05U / q11EdgeS005G010082Y) = N3.frac (550499143903826113453) (6474492308075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P05AtanArgument = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (550499143903826113453 : Int) * 6474492308075000000000 = (550499143903826113453 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P05U / q11EdgeS005G010082Y) = q11EdgeS005G010082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P05LogK : Int := 0
def q11EdgeS005G010082P05LogDown : Rat := ((22346130843 : Rat) / 17179869184)
def q11EdgeS005G010082P05LogUp : Rat := ((1430152373953 : Rat) / 1099511627776)
def q11EdgeS005G010082P05LogY : Rat := ((5166261659 : Rat) / 39526000027)
theorem q11EdgeS005G010082P05LogK_exact : logRed q11EdgeS005G010082P05LogArgument = q11EdgeS005G010082P05LogK := by
  have hBridge1 : q11EdgeS005G010082P05LogArgument = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32460659923304018715970684654735731006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-5559270572100454240597548503216142699558311 : Int) * 42222099954761186161776321184917555227583209 + (7231032219473630365905331889704717486515248 : Int) * 32460659923304018715970684654735731006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P05LogArgument.num = (42222099954761186161776321184917555227583209 : Int) ∧ q11EdgeS005G010082P05LogArgument.den = (32460659923304018715970684654735731006250000 : Nat) := N3.canonical hInt2 (-5559270572100454240597548503216142699558311) (7231032219473630365905331889704717486515248) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 42222099954761186161776321184917555227583209 := by decide +kernel
  have hInt6 : (42222099954761186161776321184917555227583209 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 42222099954761186161776321184917555227583209 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 32460659923304018715970684654735731006250000 := by decide +kernel
  have hInt9 : (32460659923304018715970684654735731006250000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 32460659923304018715970684654735731006250000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42222099954761186161776321184917555227583209 : Int) * 1 * (32460659923304018715970684654735731006250000 : Int) = (42222099954761186161776321184917555227583209 : Int) * 32460659923304018715970684654735731006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P05LogArgument / pow2z (0 : Int)) = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (32460659923304018715970684654735731006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (42222099954761186161776321184917555227583209 : Int) * 3 ≤ (4 : Int) * 32460659923304018715970684654735731006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (32460659923304018715970684654735731006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 32460659923304018715970684654735731006250000 ≤ (42222099954761186161776321184917555227583209 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42222099954761186161776321184917555227583209 : Int) - (Nat.log2 32460659923304018715970684654735731006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G010082P05LogDown_exact : rdn (q11EdgeS005G010082P05LogArgument / pow2z q11EdgeS005G010082P05LogK) = q11EdgeS005G010082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogArgument = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42222099954761186161776321184917555227583209 : Int) * 1 * (32460659923304018715970684654735731006250000 : Int) = (42222099954761186161776321184917555227583209 : Int) * 32460659923304018715970684654735731006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P05LogArgument / pow2z q11EdgeS005G010082P05LogK) = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32460659923304018715970684654735731006250000 : Nat) := by decide +kernel
  have hInt17 : (1430152373952 : Int) * 32460659923304018715970684654735731006250000 ≤ (42222099954761186161776321184917555227583209 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (42222099954761186161776321184917555227583209 : Int) * 1099511627776 < ((1430152373952 : Int)+1) * 32460659923304018715970684654735731006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P05LogArgument / pow2z q11EdgeS005G010082P05LogK)) = N3.frac (1430152373952) 1099511627776 := root129_rdn_cert (1430152373952 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P05LogDown = N3.frac (22346130843) (17179869184) := by simp only [q11EdgeS005G010082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1430152373952 : Int) * 17179869184 = (22346130843 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P05LogArgument / pow2z q11EdgeS005G010082P05LogK)) = q11EdgeS005G010082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P05LogUp_exact : rup (q11EdgeS005G010082P05LogArgument / pow2z q11EdgeS005G010082P05LogK) = q11EdgeS005G010082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogArgument = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42222099954761186161776321184917555227583209 : Int) * 1 * (32460659923304018715970684654735731006250000 : Int) = (42222099954761186161776321184917555227583209 : Int) * 32460659923304018715970684654735731006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P05LogArgument / pow2z q11EdgeS005G010082P05LogK) = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32460659923304018715970684654735731006250000 : Nat) := by decide +kernel
  have hInt17 : ((1430152373953 : Int)-1) * 32460659923304018715970684654735731006250000 < (42222099954761186161776321184917555227583209 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (42222099954761186161776321184917555227583209 : Int) * 1099511627776 ≤ (1430152373953 : Int) * 32460659923304018715970684654735731006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P05LogArgument / pow2z q11EdgeS005G010082P05LogK)) = N3.frac (1430152373953) 1099511627776 := root129_rup_cert (1430152373953 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P05LogUp = N3.frac (1430152373953) (1099511627776) := by simp only [q11EdgeS005G010082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1430152373953 : Int) * 1099511627776 = (1430152373953 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P05LogArgument / pow2z q11EdgeS005G010082P05LogK)) = q11EdgeS005G010082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P05LogY_exact : logCoordinate q11EdgeS005G010082P05LogDown = q11EdgeS005G010082P05LogY := by
  have hBridge1 : q11EdgeS005G010082P05LogDown = N3.frac (22346130843) (17179869184) := by simp only [q11EdgeS005G010082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((22346130843 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (5166261659 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P05LogDown - (1 : Rat)) = N3.frac (5166261659) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((22346130843 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (39526000027 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P05LogDown + (1 : Rat)) = N3.frac (39526000027) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5166261659 : Int) * 17179869184 * (39526000027 : Int) = (5166261659 : Int) * 17179869184 * (39526000027 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P05LogDown - (1 : Rat)) / (q11EdgeS005G010082P05LogDown + (1 : Rat))) = N3.frac (5166261659) (39526000027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P05LogDown = ((q11EdgeS005G010082P05LogDown - (1 : Rat)) / (q11EdgeS005G010082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P05LogDown = N3.frac (5166261659) (39526000027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5166261659 : Int) * 39526000027 = (5166261659 : Int) * 39526000027 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P05LogDown = q11EdgeS005G010082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P05LogH0 : Rat := ((32435720984268899127168814457636904185233288138447493637857345879435083819707710196486934253536329824321862412 : Rat) / 32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785)
def q11EdgeS005G010082P05LogH1 : Rat := ((6952298578908222319403748954550391896329188935465271407886280527261422118602619146036867 : Rat) / 20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665)
def q11EdgeS005G010082P05LogH2 : Rat := ((2675275418427852051157929174992626451932879921911617047288893446752 : Rat) / 13212969685070978611221738664021178268513982751750229432467191994385)
def q11EdgeS005G010082P05LogH3 : Rat := ((244894444565713672908278582035519280813208575 : Rat) / 1691471563773206071750551958563620995544288613)
def q11EdgeS005G010082P05LogH4 : Rat := ((17425563795241724898548 : Rat) / 154668163135305996072171)
def q11EdgeS005G010082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P05LogP1 : Rat := ((26690259529253432281 : Rat) / 1562304678134404000729)
def q11EdgeS005G010082P05LogP2 : Rat := ((712369953738903648546897139219052862961 : Rat) / 2440795907320643682179728655935961032531441)
def q11EdgeS005G010082P05LogP3 : Rat := ((19013338946133599825933603203514627771464220531088786644041 : Rat) / 3813266864378348805547399325835837884131019553174669388879420489)
def q11EdgeS005G010082P05LogP4 : Rat := ((507470950989967724319741868558538776182626565645438052590244093929410645687521 : Rat) / 5957484661193204223242193454479984724661207876347327106906121326701031157896653536481)
def q11EdgeS005G010082P05LogP5 : Rat := ((13544531385479287558078062178605536420404339602041608541628685163347567058486708919559880260265401 : Rat) / 9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649)
def q11EdgeS005G010082P05LogP6 : Rat := ((361507057880560748463222246112479561650837305590594756960336844470392364357719414575565135652314725079702063240809681 : Rat) / 14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121)
theorem q11EdgeS005G010082P05LogH6_exact : hsum (q11EdgeS005G010082P05LogY ^ 2) 6 0 = q11EdgeS005G010082P05LogH6 := by
  have hBridge1 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge8 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P05LogH5_exact : hsum (q11EdgeS005G010082P05LogY ^ 2) 5 1 = q11EdgeS005G010082P05LogH5 := by
  have hBridge1 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge8 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26690259529253432281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1562304678134404000729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH6)) = q11EdgeS005G010082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 5 0 q11EdgeS005G010082P05LogH6 q11EdgeS005G010082P05LogH5 q11EdgeS005G010082P05LogH6_exact hBridge32
theorem q11EdgeS005G010082P05LogH4_exact : hsum (q11EdgeS005G010082P05LogY ^ 2) 4 2 = q11EdgeS005G010082P05LogH4 := by
  have hBridge1 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge8 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogH4 = N3.frac (17425563795241724898548) (154668163135305996072171) := by simp only [q11EdgeS005G010082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17185351459478444008019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26690259529253432281 : Int) * (1 : Int) * (17185351459478444008019 : Int) = (26690259529253432281 : Int) * 1562304678134404000729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH5) = N3.frac (26690259529253432281) (17185351459478444008019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17185351459478444008019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (154668163135305996072171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17185351459478444008019 + (26690259529253432281 : Int) * 9) * (154668163135305996072171 : Int) = (17425563795241724898548 : Int) * 9 * 17185351459478444008019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH5)) = N3.frac (17425563795241724898548) (154668163135305996072171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154668163135305996072171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (154668163135305996072171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17425563795241724898548 : Int) * 154668163135305996072171 = (17425563795241724898548 : Int) * 154668163135305996072171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH5)) = q11EdgeS005G010082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 4 1 q11EdgeS005G010082P05LogH5 q11EdgeS005G010082P05LogH4 q11EdgeS005G010082P05LogH5_exact hBridge32
theorem q11EdgeS005G010082P05LogH3_exact : hsum (q11EdgeS005G010082P05LogY ^ 2) 3 3 = q11EdgeS005G010082P05LogH3 := by
  have hBridge1 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge8 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogH3 = N3.frac (244894444565713672908278582035519280813208575) (1691471563773206071750551958563620995544288613) := by simp only [q11EdgeS005G010082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P05LogH4 = N3.frac (17425563795241724898548) (154668163135305996072171) := by simp only [q11EdgeS005G010082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (154668163135305996072171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (241638794824743724535793136937660142220612659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26690259529253432281 : Int) * (17425563795241724898548 : Int) * (241638794824743724535793136937660142220612659 : Int) = (465092820138564053212206442551305513227988 : Int) * 1562304678134404000729 * 154668163135305996072171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH4) = N3.frac (465092820138564053212206442551305513227988) (241638794824743724535793136937660142220612659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (241638794824743724535793136937660142220612659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1691471563773206071750551958563620995544288613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 241638794824743724535793136937660142220612659 + (465092820138564053212206442551305513227988 : Int) * 7) * (1691471563773206071750551958563620995544288613 : Int) = (244894444565713672908278582035519280813208575 : Int) * 7 * 241638794824743724535793136937660142220612659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH4)) = N3.frac (244894444565713672908278582035519280813208575) (1691471563773206071750551958563620995544288613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1691471563773206071750551958563620995544288613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1691471563773206071750551958563620995544288613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (244894444565713672908278582035519280813208575 : Int) * 1691471563773206071750551958563620995544288613 = (244894444565713672908278582035519280813208575 : Int) * 1691471563773206071750551958563620995544288613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH4)) = q11EdgeS005G010082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 3 2 q11EdgeS005G010082P05LogH4 q11EdgeS005G010082P05LogH3 q11EdgeS005G010082P05LogH4_exact hBridge32
theorem q11EdgeS005G010082P05LogH2_exact : hsum (q11EdgeS005G010082P05LogY ^ 2) 2 4 = q11EdgeS005G010082P05LogH2 := by
  have hBridge1 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge8 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogH2 = N3.frac (2675275418427852051157929174992626451932879921911617047288893446752) (13212969685070978611221738664021178268513982751750229432467191994385) := by simp only [q11EdgeS005G010082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P05LogH3 = N3.frac (244894444565713672908278582035519280813208575) (1691471563773206071750551958563620995544288613) := by simp only [q11EdgeS005G010082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1691471563773206071750551958563620995544288613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2642593937014195722244347732804235653702796550350045886493438398877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26690259529253432281 : Int) * (244894444565713672908278582035519280813208575 : Int) * (2642593937014195722244347732804235653702796550350045886493438398877 : Int) = (6536296282731265782716288437678159646016674312314232159091009575 : Int) * 1562304678134404000729 * 1691471563773206071750551958563620995544288613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH3) = N3.frac (6536296282731265782716288437678159646016674312314232159091009575) (2642593937014195722244347732804235653702796550350045886493438398877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2642593937014195722244347732804235653702796550350045886493438398877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13212969685070978611221738664021178268513982751750229432467191994385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2642593937014195722244347732804235653702796550350045886493438398877 + (6536296282731265782716288437678159646016674312314232159091009575 : Int) * 5) * (13212969685070978611221738664021178268513982751750229432467191994385 : Int) = (2675275418427852051157929174992626451932879921911617047288893446752 : Int) * 5 * 2642593937014195722244347732804235653702796550350045886493438398877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH3)) = N3.frac (2675275418427852051157929174992626451932879921911617047288893446752) (13212969685070978611221738664021178268513982751750229432467191994385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13212969685070978611221738664021178268513982751750229432467191994385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13212969685070978611221738664021178268513982751750229432467191994385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2675275418427852051157929174992626451932879921911617047288893446752 : Int) * 13212969685070978611221738664021178268513982751750229432467191994385 = (2675275418427852051157929174992626451932879921911617047288893446752 : Int) * 13212969685070978611221738664021178268513982751750229432467191994385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH3)) = q11EdgeS005G010082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 2 3 q11EdgeS005G010082P05LogH3 q11EdgeS005G010082P05LogH2 q11EdgeS005G010082P05LogH3_exact hBridge32
theorem q11EdgeS005G010082P05LogH1_exact : hsum (q11EdgeS005G010082P05LogY ^ 2) 1 5 = q11EdgeS005G010082P05LogH1 := by
  have hBridge1 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge8 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogH1 = N3.frac (6952298578908222319403748954550391896329188935465271407886280527261422118602619146036867) (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665) := by simp only [q11EdgeS005G010082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P05LogH2 = N3.frac (2675275418427852051157929174992626451932879921911617047288893446752) (13212969685070978611221738664021178268513982751750229432467191994385) := by simp only [q11EdgeS005G010082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13212969685070978611221738664021178268513982751750229432467191994385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26690259529253432281 : Int) * (2675275418427852051157929174992626451932879921911617047288893446752 : Int) * (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 : Int) = (71403795230071441559015514626009539345493838284108599409710394921731131231984311401312 : Int) * 1562304678134404000729 * 13212969685070978611221738664021178268513982751750229432467191994385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH2) = N3.frac (71403795230071441559015514626009539345493838284108599409710394921731131231984311401312) (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 + (71403795230071441559015514626009539345493838284108599409710394921731131231984311401312 : Int) * 3) * (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 : Int) = (6952298578908222319403748954550391896329188935465271407886280527261422118602619146036867 : Int) * 3 * 20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH2)) = N3.frac (6952298578908222319403748954550391896329188935465271407886280527261422118602619146036867) (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6952298578908222319403748954550391896329188935465271407886280527261422118602619146036867 : Int) * 20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 = (6952298578908222319403748954550391896329188935465271407886280527261422118602619146036867 : Int) * 20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH2)) = q11EdgeS005G010082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 1 4 q11EdgeS005G010082P05LogH2 q11EdgeS005G010082P05LogH1 q11EdgeS005G010082P05LogH2_exact hBridge32
theorem q11EdgeS005G010082P05LogH0_exact : hsum (q11EdgeS005G010082P05LogY ^ 2) 0 6 = q11EdgeS005G010082P05LogH0 := by
  have hBridge1 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge8 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P05LogH0 = N3.frac (32435720984268899127168814457636904185233288138447493637857345879435083819707710196486934253536329824321862412) (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785) := by simp only [q11EdgeS005G010082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P05LogH1 = N3.frac (6952298578908222319403748954550391896329188935465271407886280527261422118602619146036867) (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665) := by simp only [q11EdgeS005G010082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26690259529253432281 : Int) * (6952298578908222319403748954550391896329188935465271407886280527261422118602619146036867 : Int) * (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 : Int) = (185558653395920276063962161404573987879187586253373948121702970120291017437754668717689646334810038313903627 : Int) * 1562304678134404000729 * 20642684351034452633534200319773147070951085291543488425429710397019072962111904503906665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH1) = N3.frac (185558653395920276063962161404573987879187586253373948121702970120291017437754668717689646334810038313903627) (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 + (185558653395920276063962161404573987879187586253373948121702970120291017437754668717689646334810038313903627 : Int) * 1) * (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 : Int) = (32435720984268899127168814457636904185233288138447493637857345879435083819707710196486934253536329824321862412 : Int) * 1 * 32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH1)) = N3.frac (32435720984268899127168814457636904185233288138447493637857345879435083819707710196486934253536329824321862412) (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32435720984268899127168814457636904185233288138447493637857345879435083819707710196486934253536329824321862412 : Int) * 32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 = (32435720984268899127168814457636904185233288138447493637857345879435083819707710196486934253536329824321862412 : Int) * 32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P05LogY ^ 2) * q11EdgeS005G010082P05LogH1)) = q11EdgeS005G010082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 0 5 q11EdgeS005G010082P05LogH1 q11EdgeS005G010082P05LogH0 q11EdgeS005G010082P05LogH1_exact hBridge32
theorem q11EdgeS005G010082P05LogP0_exact : (q11EdgeS005G010082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P05LogP0 := by
  have hBridge1 : q11EdgeS005G010082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P05LogP1_exact : (q11EdgeS005G010082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P05LogP1 := by
  have hBridge1 : q11EdgeS005G010082P05LogP1 = N3.frac (26690259529253432281) (1562304678134404000729) := by simp only [q11EdgeS005G010082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge10 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (26690259529253432281 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 1 * 1562304678134404000729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P05LogP0 * (q11EdgeS005G010082P05LogY ^ 2)) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26690259529253432281 : Int) * 1562304678134404000729 = (26690259529253432281 : Int) * 1562304678134404000729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P05LogP0 * (q11EdgeS005G010082P05LogY ^ 2)) = q11EdgeS005G010082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 0 q11EdgeS005G010082P05LogP0 q11EdgeS005G010082P05LogP1 q11EdgeS005G010082P05LogP0_exact hBridge19
theorem q11EdgeS005G010082P05LogP2_exact : (q11EdgeS005G010082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P05LogP2 := by
  have hBridge1 : q11EdgeS005G010082P05LogP2 = N3.frac (712369953738903648546897139219052862961) (2440795907320643682179728655935961032531441) := by simp only [q11EdgeS005G010082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P05LogP1 = N3.frac (26690259529253432281) (1562304678134404000729) := by simp only [q11EdgeS005G010082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge10 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge9.trans hBridge8
  have hInt11 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2440795907320643682179728655935961032531441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26690259529253432281 : Int) * (26690259529253432281 : Int) * (2440795907320643682179728655935961032531441 : Int) = (712369953738903648546897139219052862961 : Int) * 1562304678134404000729 * 1562304678134404000729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P05LogP1 * (q11EdgeS005G010082P05LogY ^ 2)) = N3.frac (712369953738903648546897139219052862961) (2440795907320643682179728655935961032531441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2440795907320643682179728655935961032531441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2440795907320643682179728655935961032531441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (712369953738903648546897139219052862961 : Int) * 2440795907320643682179728655935961032531441 = (712369953738903648546897139219052862961 : Int) * 2440795907320643682179728655935961032531441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P05LogP1 * (q11EdgeS005G010082P05LogY ^ 2)) = q11EdgeS005G010082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 1 q11EdgeS005G010082P05LogP1 q11EdgeS005G010082P05LogP2 q11EdgeS005G010082P05LogP1_exact hBridge19
theorem q11EdgeS005G010082P05LogP3_exact : (q11EdgeS005G010082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P05LogP3 := by
  have hBridge1 : q11EdgeS005G010082P05LogP3 = N3.frac (19013338946133599825933603203514627771464220531088786644041) (3813266864378348805547399325835837884131019553174669388879420489) := by simp only [q11EdgeS005G010082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P05LogP2 = N3.frac (712369953738903648546897139219052862961) (2440795907320643682179728655935961032531441) := by simp only [q11EdgeS005G010082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge10 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge9.trans hBridge8
  have hInt11 : (2440795907320643682179728655935961032531441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3813266864378348805547399325835837884131019553174669388879420489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (712369953738903648546897139219052862961 : Int) * (26690259529253432281 : Int) * (3813266864378348805547399325835837884131019553174669388879420489 : Int) = (19013338946133599825933603203514627771464220531088786644041 : Int) * 2440795907320643682179728655935961032531441 * 1562304678134404000729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P05LogP2 * (q11EdgeS005G010082P05LogY ^ 2)) = N3.frac (19013338946133599825933603203514627771464220531088786644041) (3813266864378348805547399325835837884131019553174669388879420489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3813266864378348805547399325835837884131019553174669388879420489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3813266864378348805547399325835837884131019553174669388879420489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19013338946133599825933603203514627771464220531088786644041 : Int) * 3813266864378348805547399325835837884131019553174669388879420489 = (19013338946133599825933603203514627771464220531088786644041 : Int) * 3813266864378348805547399325835837884131019553174669388879420489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P05LogP2 * (q11EdgeS005G010082P05LogY ^ 2)) = q11EdgeS005G010082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 2 q11EdgeS005G010082P05LogP2 q11EdgeS005G010082P05LogP3 q11EdgeS005G010082P05LogP2_exact hBridge19
theorem q11EdgeS005G010082P05LogP4_exact : (q11EdgeS005G010082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P05LogP4 := by
  have hBridge1 : q11EdgeS005G010082P05LogP4 = N3.frac (507470950989967724319741868558538776182626565645438052590244093929410645687521) (5957484661193204223242193454479984724661207876347327106906121326701031157896653536481) := by simp only [q11EdgeS005G010082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P05LogP3 = N3.frac (19013338946133599825933603203514627771464220531088786644041) (3813266864378348805547399325835837884131019553174669388879420489) := by simp only [q11EdgeS005G010082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge10 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge9.trans hBridge8
  have hInt11 : (3813266864378348805547399325835837884131019553174669388879420489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5957484661193204223242193454479984724661207876347327106906121326701031157896653536481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19013338946133599825933603203514627771464220531088786644041 : Int) * (26690259529253432281 : Int) * (5957484661193204223242193454479984724661207876347327106906121326701031157896653536481 : Int) = (507470950989967724319741868558538776182626565645438052590244093929410645687521 : Int) * 3813266864378348805547399325835837884131019553174669388879420489 * 1562304678134404000729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P05LogP3 * (q11EdgeS005G010082P05LogY ^ 2)) = N3.frac (507470950989967724319741868558538776182626565645438052590244093929410645687521) (5957484661193204223242193454479984724661207876347327106906121326701031157896653536481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5957484661193204223242193454479984724661207876347327106906121326701031157896653536481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5957484661193204223242193454479984724661207876347327106906121326701031157896653536481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (507470950989967724319741868558538776182626565645438052590244093929410645687521 : Int) * 5957484661193204223242193454479984724661207876347327106906121326701031157896653536481 = (507470950989967724319741868558538776182626565645438052590244093929410645687521 : Int) * 5957484661193204223242193454479984724661207876347327106906121326701031157896653536481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P05LogP3 * (q11EdgeS005G010082P05LogY ^ 2)) = q11EdgeS005G010082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 3 q11EdgeS005G010082P05LogP3 q11EdgeS005G010082P05LogP4 q11EdgeS005G010082P05LogP3_exact hBridge19
theorem q11EdgeS005G010082P05LogP5_exact : (q11EdgeS005G010082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P05LogP5 := by
  have hBridge1 : q11EdgeS005G010082P05LogP5 = N3.frac (13544531385479287558078062178605536420404339602041608541628685163347567058486708919559880260265401) (9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649) := by simp only [q11EdgeS005G010082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P05LogP4 = N3.frac (507470950989967724319741868558538776182626565645438052590244093929410645687521) (5957484661193204223242193454479984724661207876347327106906121326701031157896653536481) := by simp only [q11EdgeS005G010082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge10 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge9.trans hBridge8
  have hInt11 : (5957484661193204223242193454479984724661207876347327106906121326701031157896653536481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (507470950989967724319741868558538776182626565645438052590244093929410645687521 : Int) * (26690259529253432281 : Int) * (9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649 : Int) = (13544531385479287558078062178605536420404339602041608541628685163347567058486708919559880260265401 : Int) * 5957484661193204223242193454479984724661207876347327106906121326701031157896653536481 * 1562304678134404000729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P05LogP4 * (q11EdgeS005G010082P05LogY ^ 2)) = N3.frac (13544531385479287558078062178605536420404339602041608541628685163347567058486708919559880260265401) (9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13544531385479287558078062178605536420404339602041608541628685163347567058486708919559880260265401 : Int) * 9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649 = (13544531385479287558078062178605536420404339602041608541628685163347567058486708919559880260265401 : Int) * 9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P05LogP4 * (q11EdgeS005G010082P05LogY ^ 2)) = q11EdgeS005G010082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 4 q11EdgeS005G010082P05LogP4 q11EdgeS005G010082P05LogP5 q11EdgeS005G010082P05LogP4_exact hBridge19
theorem q11EdgeS005G010082P05LogP6_exact : (q11EdgeS005G010082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P05LogP6 := by
  have hBridge1 : q11EdgeS005G010082P05LogP6 = N3.frac (361507057880560748463222246112479561650837305590594756960336844470392364357719414575565135652314725079702063240809681) (14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121) := by simp only [q11EdgeS005G010082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P05LogP5 = N3.frac (13544531385479287558078062178605536420404339602041608541628685163347567058486708919559880260265401) (9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649) := by simp only [q11EdgeS005G010082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge10 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge9.trans hBridge8
  have hInt11 : (9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13544531385479287558078062178605536420404339602041608541628685163347567058486708919559880260265401 : Int) * (26690259529253432281 : Int) * (14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121 : Int) = (361507057880560748463222246112479561650837305590594756960336844470392364357719414575565135652314725079702063240809681 : Int) * 9307406156096097792526652899345549840506233925597148539606246149874399077134186299500503494141852752094649 * 1562304678134404000729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P05LogP5 * (q11EdgeS005G010082P05LogY ^ 2)) = N3.frac (361507057880560748463222246112479561650837305590594756960336844470392364357719414575565135652314725079702063240809681) (14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (361507057880560748463222246112479561650837305590594756960336844470392364357719414575565135652314725079702063240809681 : Int) * 14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121 = (361507057880560748463222246112479561650837305590594756960336844470392364357719414575565135652314725079702063240809681 : Int) * 14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P05LogP5 * (q11EdgeS005G010082P05LogY ^ 2)) = q11EdgeS005G010082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05LogY ^ 2) 5 q11EdgeS005G010082P05LogP5 q11EdgeS005G010082P05LogP6 q11EdgeS005G010082P05LogP5_exact hBridge19
def q11EdgeS005G010082P05LogPositive : QI := ⟨((144538987867 : Rat) / 549755813888), ((289077975751 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P05LogPositive_exact : logPos q11EdgeS005G010082P05LogArgument q11EdgeS005G010082P05LogK = q11EdgeS005G010082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P05LogArgument q11EdgeS005G010082P05LogK q11EdgeS005G010082P05LogDown q11EdgeS005G010082P05LogUp q11EdgeS005G010082P05LogY q11EdgeS005G010082P05LogH0 q11EdgeS005G010082P05LogP6 q11EdgeS005G010082P05LogPositive
    q11EdgeS005G010082P05LogDown_exact q11EdgeS005G010082P05LogUp_exact q11EdgeS005G010082P05LogY_exact q11EdgeS005G010082P05LogH0_exact q11EdgeS005G010082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P05LogDown = N3.frac (22346130843) (17179869184) := by simp only [q11EdgeS005G010082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P05LogUp = N3.frac (1430152373953) (1099511627776) := by simp only [q11EdgeS005G010082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P05LogY = N3.frac (5166261659) (39526000027) := by simp only [q11EdgeS005G010082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P05LogH0 = N3.frac (32435720984268899127168814457636904185233288138447493637857345879435083819707710196486934253536329824321862412) (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785) := by simp only [q11EdgeS005G010082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P05LogP6 = N3.frac (361507057880560748463222246112479561650837305590594756960336844470392364357719414575565135652314725079702063240809681) (14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121) := by simp only [q11EdgeS005G010082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 17179869184 < (22346130843 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (39526000027 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 39526000027 ≤ (5166261659 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G010082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5166261659 : Int) * (32435720984268899127168814457636904185233288138447493637857345879435083819707710196486934253536329824321862412 : Int) * (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 : Int) = (167571421703050155706830811352974417835627370480160770165908836928427110117207211774793804928498525934972243454588861508 : Int) * 39526000027 * 32250162330872978851104852296232330197354100552194119689735642909314792802269955527769244607201519786007958785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0) = N3.frac (167571421703050155706830811352974417835627370480160770165908836928427110117207211774793804928498525934972243454588861508) (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (167571421703050155706830811352974417835627370480160770165908836928427110117207211774793804928498525934972243454588861508 : Int) * (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 : Int) = (335142843406100311413661622705948835671254740960321540331817673856854220234414423549587609856997051869944486909177723016 : Int) * 1 * 1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) = N3.frac (335142843406100311413661622705948835671254740960321540331817673856854220234414423549587609856997051869944486909177723016) (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (574747731570412660519723090922755574211615871941560644360209967928306338416888020723734236166865489761115711813032365008784733489416976267 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5166261659 : Int) * (361507057880560748463222246112479561650837305590594756960336844470392364357719414575565135652314725079702063240809681 : Int) * (574747731570412660519723090922755574211615871941560644360209967928306338416888020723734236166865489761115711813032365008784733489416976267 : Int) = (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779 : Int) * 39526000027 * 14541004178965884422598902279830623201340612394509034805152710322045821983546294266254725774882049634147153055989961860472999121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) = N3.frac (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779) (574747731570412660519723090922755574211615871941560644360209967928306338416888020723734236166865489761115711813032365008784733489416976267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (39526000027 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (5166261659 : Int) * (5166261659 : Int) * (1562304678134404000729 : Int) = (26690259529253432281 : Int) * 39526000027 * 39526000027 := by decide +kernel
  have hBridge36 : (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) = N3.frac (26690259529253432281) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G010082P05LogY ^ 2) = (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogY) := pow_two q11EdgeS005G010082P05LogY
  have hBridge38 : (q11EdgeS005G010082P05LogY ^ 2) = N3.frac (26690259529253432281) (1562304678134404000729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1562304678134404000729 - (26690259529253432281 : Int) * 1) * (1562304678134404000729 : Int) = (1535614418605150568448 : Int) * 1 * 1562304678134404000729 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2)) = N3.frac (1535614418605150568448) (1562304678134404000729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (574747731570412660519723090922755574211615871941560644360209967928306338416888020723734236166865489761115711813032365008784733489416976267 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1562304678134404000729 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (564928797828383440085110432948383035683801147445841118332848993410262719307591487731441898242779354897262065487536584313164493363875938304 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1535614418605150568448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779 : Int) * 1562304678134404000729 * (564928797828383440085110432948383035683801147445841118332848993410262719307591487731441898242779354897262065487536584313164493363875938304 : Int) = (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779 : Int) * 574747731570412660519723090922755574211615871941560644360209967928306338416888020723734236166865489761115711813032365008784733489416976267 * (1535614418605150568448 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))) = N3.frac (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779) (564928797828383440085110432948383035683801147445841118332848993410262719307591487731441898242779354897262065487536584313164493363875938304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (564928797828383440085110432948383035683801147445841118332848993410262719307591487731441898242779354897262065487536584313164493363875938304 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779 : Int) * (282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152 : Int) = (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779 : Int) * 1 * 564928797828383440085110432948383035683801147445841118332848993410262719307591487731441898242779354897262065487536584313164493363875938304 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2)))) = N3.frac (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779) (282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G010082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G010082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G010082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G010082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1430152373953 : Int) * 17179869184 - (22346130843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge70 : (q11EdgeS005G010082P05LogUp - q11EdgeS005G010082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1430152373952 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22346130843 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 17179869184 * (1430152373952 : Int) = (1 : Int) * 1099511627776 * (22346130843 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G010082P05LogUp - q11EdgeS005G010082P05LogDown) / q11EdgeS005G010082P05LogDown) = N3.frac (1) (1430152373952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((335142843406100311413661622705948835671254740960321540331817673856854220234414423549587609856997051869944486909177723016 : Int) * 282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152 - (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779 : Int) * 1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195) * (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) = (28591676811877389110842599712539530790401624947166554783412376126794638557895964406302353952591622910009814132308583862334211840536727222261 : Int) * 1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 * 282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) = N3.frac (28591676811877389110842599712539530790401624947166554783412376126794638557895964406302353952591622910009814132308583862334211840536727222261) (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G010082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((28591676811877389110842599712539530790401624947166554783412376126794638557895964406302353952591622910009814132308583862334211840536727222261 : Int) * 1 + (0 : Int) * 108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520) * (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) = (28591676811877389110842599712539530790401624947166554783412376126794638557895964406302353952591622910009814132308583862334211840536727222261 : Int) * 108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) + ((q11EdgeS005G010082P05LogK : Rat) * L2.lo)) = N3.frac (28591676811877389110842599712539530790401624947166554783412376126794638557895964406302353952591622910009814132308583862334211840536727222261) (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (36249597860654604072127919447521244789710573627774805093024477077158524488903787129434188470578341939240982535450264160094721657515372707840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((335142843406100311413661622705948835671254740960321540331817673856854220234414423549587609856997051869944486909177723016 : Int) * 282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152 + (1867640052586234796205888261686764960777847517119556043890611623312434232667643972201667918577687518780390488464188339066320779 : Int) * 1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195) * (36249597860654604072127919447521244789710573627774805093024477077158524488903787129434188470578341939240982535450264160094721657515372707840 : Int) = (9530558937771823983778000168539354917300144655655165790531478093530136502615512921818813270395635735771544507256494846150545620539264740697 : Int) * 1274719917160839745002340820840710095378891093754585489765732253256438858854021667851895961594016875456191613158124887195 * 282464398914191720042555216474191517841900573722920559166424496705131359653795743865720949121389677448631032743768292156582246681937969152 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) = N3.frac (9530558937771823983778000168539354917300144655655165790531478093530136502615512921818813270395635735771544507256494846150545620539264740697) (36249597860654604072127919447521244789710573627774805093024477077158524488903787129434188470578341939240982535450264160094721657515372707840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (36249597860654604072127919447521244789710573627774805093024477077158524488903787129434188470578341939240982535450264160094721657515372707840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1430152373952 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((9530558937771823983778000168539354917300144655655165790531478093530136502615512921818813270395635735771544507256494846150545620539264740697 : Int) * 1430152373952 + (1 : Int) * 36249597860654604072127919447521244789710573627774805093024477077158524488903787129434188470578341939240982535450264160094721657515372707840) * (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) = (28591676813391511956275189892794204102858165148702572065711401149042908990196938687681461798707730370184644278843879650385298384773158307851 : Int) * 36249597860654604072127919447521244789710573627774805093024477077158524488903787129434188470578341939240982535450264160094721657515372707840 * 1430152373952 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) + ((q11EdgeS005G010082P05LogUp - q11EdgeS005G010082P05LogDown) / q11EdgeS005G010082P05LogDown)) = N3.frac (28591676813391511956275189892794204102858165148702572065711401149042908990196938687681461798707730370184644278843879650385298384773158307851) (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G010082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((28591676813391511956275189892794204102858165148702572065711401149042908990196938687681461798707730370184644278843879650385298384773158307851 : Int) * 1 + (0 : Int) * 108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520) * (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Int) = (28591676813391511956275189892794204102858165148702572065711401149042908990196938687681461798707730370184644278843879650385298384773158307851 : Int) * 108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) + ((q11EdgeS005G010082P05LogUp - q11EdgeS005G010082P05LogDown) / q11EdgeS005G010082P05LogDown)) + ((q11EdgeS005G010082P05LogK : Rat) * L2.hi)) = N3.frac (28591676813391511956275189892794204102858165148702572065711401149042908990196938687681461798707730370184644278843879650385298384773158307851) (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Nat) := by decide +kernel
  have hInt113 : (289077975734 : Int) * 108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 ≤ (28591676811877389110842599712539530790401624947166554783412376126794638557895964406302353952591622910009814132308583862334211840536727222261 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (28591676811877389110842599712539530790401624947166554783412376126794638557895964406302353952591622910009814132308583862334211840536727222261 : Int) * 1099511627776 < ((289077975734 : Int)+1) * 108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) + ((q11EdgeS005G010082P05LogK : Rat) * L2.lo))) = N3.frac (289077975734) 1099511627776 := root129_rdn_cert (289077975734 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 : Nat) := by decide +kernel
  have hInt117 : ((289077975751 : Int)-1) * 108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 < (28591676813391511956275189892794204102858165148702572065711401149042908990196938687681461798707730370184644278843879650385298384773158307851 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (28591676813391511956275189892794204102858165148702572065711401149042908990196938687681461798707730370184644278843879650385298384773158307851 : Int) * 1099511627776 ≤ (289077975751 : Int) * 108748793581963812216383758342563734369131720883324415279073431231475573466711361388302565411735025817722947606350792480284164972546118123520 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) + ((q11EdgeS005G010082P05LogUp - q11EdgeS005G010082P05LogDown) / q11EdgeS005G010082P05LogDown)) + ((q11EdgeS005G010082P05LogK : Rat) * L2.hi))) = N3.frac (289077975751) 1099511627776 := root129_rup_cert (289077975751 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G010082P05LogPositive.lo = N3.frac (144538987867) (549755813888) := by simp only [q11EdgeS005G010082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G010082P05LogPositive.hi = N3.frac (289077975751) (1099511627776) := by simp only [q11EdgeS005G010082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (289077975734 : Int) * 549755813888 = (144538987867 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) + ((q11EdgeS005G010082P05LogK : Rat) * L2.lo))) = q11EdgeS005G010082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (289077975751 : Int) * 1099511627776 = (289077975751 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P05LogY * q11EdgeS005G010082P05LogP6) / ((1 : Rat) - (q11EdgeS005G010082P05LogY ^ 2))))) + ((q11EdgeS005G010082P05LogUp - q11EdgeS005G010082P05LogDown) / q11EdgeS005G010082P05LogDown)) + ((q11EdgeS005G010082P05LogK : Rat) * L2.hi))) = q11EdgeS005G010082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G010082P05LogValue : QI := ⟨((144538987867 : Rat) / 549755813888), ((289077975751 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P05LogValue_exact : logI q11EdgeS005G010082P05LogArgument = q11EdgeS005G010082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P05LogArgument q11EdgeS005G010082P05LogK q11EdgeS005G010082P05LogPositive q11EdgeS005G010082P05LogValue q11EdgeS005G010082P05LogK_exact q11EdgeS005G010082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P05LogArgument = N3.frac (42222099954761186161776321184917555227583209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (32460659923304018715970684654735731006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 32460659923304018715970684654735731006250000 < (42222099954761186161776321184917555227583209 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P05LogPositive.lo = N3.frac (144538987867) (549755813888) := by simp only [q11EdgeS005G010082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P05LogPositive.hi = N3.frac (289077975751) (1099511627776) := by simp only [q11EdgeS005G010082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P05LogValue.lo = N3.frac (144538987867) (549755813888) := by simp only [q11EdgeS005G010082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P05LogValue.hi = N3.frac (289077975751) (1099511627776) := by simp only [q11EdgeS005G010082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (144538987867 : Int) * 549755813888 = (144538987867 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P05LogPositive.lo = q11EdgeS005G010082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (289077975751 : Int) * 1099511627776 = (289077975751 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P05LogPositive.hi = q11EdgeS005G010082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P05AtanMagnitude : Rat := ((550499143903826113453 : Rat) / 6474492308075000000000)
def q11EdgeS005G010082P05AtanReduced : Rat := ((550499143903826113453 : Rat) / 6474492308075000000000)
def q11EdgeS005G010082P05AtanRatio : Rat := ((550499143903826113453 : Rat) / 6474492308075000000000)
def q11EdgeS005G010082P05AtanDown : Rat := ((23371724801 : Rat) / 274877906944)
def q11EdgeS005G010082P05AtanUp : Rat := ((93486899205 : Rat) / 1099511627776)
def q11EdgeS005G010082P05AtanIndex : Nat := 0
theorem q11EdgeS005G010082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P05AtanArgument = q11EdgeS005G010082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P05AtanArgument = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 6474492308075000000000 ≤ (550499143903826113453 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P05AtanMagnitude = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (550499143903826113453 : Int) * 6474492308075000000000 = (550499143903826113453 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P05AtanArgument = q11EdgeS005G010082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P05AtanMagnitude = q11EdgeS005G010082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P05AtanMagnitude = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (550499143903826113453 : Int) * 1 ≤ (1 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P05AtanReduced = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (550499143903826113453 : Int) * 6474492308075000000000 = (550499143903826113453 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P05AtanMagnitude = q11EdgeS005G010082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P05AtanIndex_exact : atIdx q11EdgeS005G010082P05AtanReduced = q11EdgeS005G010082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P05AtanReduced = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (550499143903826113453 : Int) * 8 < (1 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G010082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G010082P05AtanIndex]
theorem q11EdgeS005G010082P05AtanRatio_exact : (q11EdgeS005G010082P05AtanReduced - (q11EdgeS005G010082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P05AtanReduced * ((q11EdgeS005G010082P05AtanIndex : Rat) / 4)) = q11EdgeS005G010082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P05AtanReduced = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G010082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G010082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G010082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((550499143903826113453 : Int) * 1 - (0 : Int) * 6474492308075000000000) * (6474492308075000000000 : Int) = (550499143903826113453 : Int) * 6474492308075000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P05AtanReduced - ((q11EdgeS005G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (550499143903826113453) (6474492308075000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (550499143903826113453 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6474492308075000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P05AtanReduced * ((q11EdgeS005G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P05AtanReduced * ((q11EdgeS005G010082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (550499143903826113453 : Int) * 1 * (6474492308075000000000 : Int) = (550499143903826113453 : Int) * 6474492308075000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P05AtanReduced - ((q11EdgeS005G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P05AtanReduced * ((q11EdgeS005G010082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (550499143903826113453) (6474492308075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P05AtanRatio = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (550499143903826113453 : Int) * 6474492308075000000000 = (550499143903826113453 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P05AtanReduced - ((q11EdgeS005G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P05AtanReduced * ((q11EdgeS005G010082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P05AtanDown_exact : rdn q11EdgeS005G010082P05AtanRatio = q11EdgeS005G010082P05AtanDown := by
  have hBridge1 : q11EdgeS005G010082P05AtanRatio = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6474492308075000000000 : Nat) := by decide +kernel
  have hInt3 : (93486899204 : Int) * 6474492308075000000000 ≤ (550499143903826113453 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (550499143903826113453 : Int) * 1099511627776 < ((93486899204 : Int)+1) * 6474492308075000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P05AtanRatio) = N3.frac (93486899204) 1099511627776 := root129_rdn_cert (93486899204 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (93486899204 : Int) * 274877906944 = (23371724801 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P05AtanRatio) = q11EdgeS005G010082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P05AtanUp_exact : rup q11EdgeS005G010082P05AtanRatio = q11EdgeS005G010082P05AtanUp := by
  have hBridge1 : q11EdgeS005G010082P05AtanRatio = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6474492308075000000000 : Nat) := by decide +kernel
  have hInt3 : ((93486899205 : Int)-1) * 6474492308075000000000 < (550499143903826113453 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (550499143903826113453 : Int) * 1099511627776 ≤ (93486899205 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P05AtanRatio) = N3.frac (93486899205) 1099511627776 := root129_rup_cert (93486899205 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P05AtanUp = N3.frac (93486899205) (1099511627776) := by simp only [q11EdgeS005G010082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (93486899205 : Int) * 1099511627776 = (93486899205 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P05AtanRatio) = q11EdgeS005G010082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P05AtanH0 : Rat := ((8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G010082P05AtanH1 : Rat := ((37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G010082P05AtanH2 : Rat := ((297396876824419611917885251320017732893226182906808663164147747795406533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G010082P05AtanH3 : Rat := ((562030898374984837251131890603437522425860268095 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G010082P05AtanH4 : Rat := ((826220363303494451204087 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G010082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P05AtanP1 : Rat := ((546237520173678489601 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G010082P05AtanP2 : Rat := ((298375428445489814904156276790084665139201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G010082P05AtanP3 : Rat := ((162983854114823205424969284739432328805833206195808288095948801 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G010082P05AtanP4 : Rat := ((89027896300029612581797991315595376200084797799194068935395773639075375924706918401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G010082P05AtanP5 : Rat := ((48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G010082P05AtanP6 : Rat := ((26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G010082P05AtanH6_exact : hsum (-q11EdgeS005G010082P05AtanDown ^ 2) 6 0 = q11EdgeS005G010082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge8 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (-546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P05AtanH5_exact : hsum (-q11EdgeS005G010082P05AtanDown ^ 2) 5 1 = q11EdgeS005G010082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge8 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (-546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-546237520173678489601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH6)) = q11EdgeS005G010082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P05AtanDown ^ 2) 5 0 q11EdgeS005G010082P05AtanH6 q11EdgeS005G010082P05AtanH5 q11EdgeS005G010082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_974698f8aa96af2b : q11EdgeS005G010082P05AtanH4 = N3.frac (826220363303494451204087) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanH4_exact : hsum (-q11EdgeS005G010082P05AtanDown ^ 2) 4 2 = q11EdgeS005G010082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge8 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (-546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P05AtanH4 = N3.frac (826220363303494451204087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_974698f8aa96af2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-546237520173678489601 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-546237520173678489601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH5) = N3.frac (-546237520173678489601) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-546237520173678489601 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826220363303494451204087 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH5)) = N3.frac (826220363303494451204087) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826220363303494451204087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826220363303494451204087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH5)) = q11EdgeS005G010082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P05AtanDown ^ 2) 4 1 q11EdgeS005G010082P05AtanH5 q11EdgeS005G010082P05AtanH4 q11EdgeS005G010082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_299334a89c8d980f : q11EdgeS005G010082P05AtanH3 = N3.frac (562030898374984837251131890603437522425860268095) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanH3_exact : hsum (-q11EdgeS005G010082P05AtanDown ^ 2) 3 3 = q11EdgeS005G010082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge8 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (-546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P05AtanH3 = N3.frac (562030898374984837251131890603437522425860268095) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_299334a89c8d980f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P05AtanH4 = N3.frac (826220363303494451204087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_974698f8aa96af2b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-546237520173678489601 : Int) * (826220363303494451204087 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-451312562367896521135621899794650225958199287 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH4) = N3.frac (-451312562367896521135621899794650225958199287) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-451312562367896521135621899794650225958199287 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562030898374984837251131890603437522425860268095 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH4)) = N3.frac (562030898374984837251131890603437522425860268095) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562030898374984837251131890603437522425860268095 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562030898374984837251131890603437522425860268095 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH4)) = q11EdgeS005G010082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P05AtanDown ^ 2) 3 2 q11EdgeS005G010082P05AtanH4 q11EdgeS005G010082P05AtanH3 q11EdgeS005G010082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_81fbba34944f0b9f : q11EdgeS005G010082P05AtanH2 = N3.frac (297396876824419611917885251320017732893226182906808663164147747795406533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanH2_exact : hsum (-q11EdgeS005G010082P05AtanDown ^ 2) 2 4 = q11EdgeS005G010082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge8 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (-546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P05AtanH2 = N3.frac (297396876824419611917885251320017732893226182906808663164147747795406533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_81fbba34944f0b9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P05AtanH3 = N3.frac (562030898374984837251131890603437522425860268095) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_299334a89c8d980f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-546237520173678489601 : Int) * (562030898374984837251131890603437522425860268095 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-307002364189336425076522392971186403212494890064240901265816529580095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH3) = N3.frac (-307002364189336425076522392971186403212494890064240901265816529580095) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-307002364189336425076522392971186403212494890064240901265816529580095 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297396876824419611917885251320017732893226182906808663164147747795406533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH3)) = N3.frac (297396876824419611917885251320017732893226182906808663164147747795406533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297396876824419611917885251320017732893226182906808663164147747795406533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297396876824419611917885251320017732893226182906808663164147747795406533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH3)) = q11EdgeS005G010082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P05AtanDown ^ 2) 2 3 q11EdgeS005G010082P05AtanH3 q11EdgeS005G010082P05AtanH2 q11EdgeS005G010082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7667c5d6d1128bcc : q11EdgeS005G010082P05AtanH1 = N3.frac (37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanH1_exact : hsum (-q11EdgeS005G010082P05AtanDown ^ 2) 1 5 = q11EdgeS005G010082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge8 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (-546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P05AtanH1 = N3.frac (37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7667c5d6d1128bcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P05AtanH2 = N3.frac (297396876824419611917885251320017732893226182906808663164147747795406533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_81fbba34944f0b9f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-546237520173678489601 : Int) * (297396876824419611917885251320017732893226182906808663164147747795406533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-162449332503967884632307922796964102058913266295513334532620511026799478349230244217207963333 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH2) = N3.frac (-162449332503967884632307922796964102058913266295513334532620511026799478349230244217207963333) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-162449332503967884632307922796964102058913266295513334532620511026799478349230244217207963333 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH2)) = N3.frac (37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH2)) = q11EdgeS005G010082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P05AtanDown ^ 2) 1 4 q11EdgeS005G010082P05AtanH2 q11EdgeS005G010082P05AtanH1 q11EdgeS005G010082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d2b04478c8cf4c2 : q11EdgeS005G010082P05AtanH0 = N3.frac (8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanH0_exact : hsum (-q11EdgeS005G010082P05AtanDown ^ 2) 0 6 = q11EdgeS005G010082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge8 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (-546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P05AtanH0 = N3.frac (8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3d2b04478c8cf4c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P05AtanH1 = N3.frac (37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7667c5d6d1128bcc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-546237520173678489601 : Int) * (37481975510157334989608568399008344314172222648650988577223254993042166941277232086051975545147 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-20474061353878890368398807547891293647227203699168135194177546690014609403193706205614581443397186887303319545516347 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH1) = N3.frac (-20474061353878890368398807547891293647227203699168135194177546690014609403193706205614581443397186887303319545516347) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-20474061353878890368398807547891293647227203699168135194177546690014609403193706205614581443397186887303319545516347 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH1)) = N3.frac (8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P05AtanDown ^ 2)) * q11EdgeS005G010082P05AtanH1)) = q11EdgeS005G010082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P05AtanDown ^ 2) 0 5 q11EdgeS005G010082P05AtanH1 q11EdgeS005G010082P05AtanH0 q11EdgeS005G010082P05AtanH1_exact hBridge33
theorem q11EdgeS005G010082P05AtanP0_exact : (q11EdgeS005G010082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8be6b3172c3576bc : q11EdgeS005G010082P05AtanP1 = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanP1_exact : (q11EdgeS005G010082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P05AtanP1 = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8be6b3172c3576bc
  have hBridge2 : q11EdgeS005G010082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge10 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (546237520173678489601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P05AtanP0 * (q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (546237520173678489601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (546237520173678489601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P05AtanP0 * (q11EdgeS005G010082P05AtanDown ^ 2)) = q11EdgeS005G010082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05AtanDown ^ 2) 0 q11EdgeS005G010082P05AtanP0 q11EdgeS005G010082P05AtanP1 q11EdgeS005G010082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ce3167ff62f68b5f : q11EdgeS005G010082P05AtanP2 = N3.frac (298375428445489814904156276790084665139201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanP2_exact : (q11EdgeS005G010082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P05AtanP2 = N3.frac (298375428445489814904156276790084665139201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ce3167ff62f68b5f
  have hBridge2 : q11EdgeS005G010082P05AtanP1 = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8be6b3172c3576bc
  have hBridge3 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge10 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (546237520173678489601 : Int) * (546237520173678489601 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (298375428445489814904156276790084665139201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P05AtanP1 * (q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (298375428445489814904156276790084665139201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298375428445489814904156276790084665139201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (298375428445489814904156276790084665139201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P05AtanP1 * (q11EdgeS005G010082P05AtanDown ^ 2)) = q11EdgeS005G010082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05AtanDown ^ 2) 1 q11EdgeS005G010082P05AtanP1 q11EdgeS005G010082P05AtanP2 q11EdgeS005G010082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5fbc0c99d017ccc4 : q11EdgeS005G010082P05AtanP3 = N3.frac (162983854114823205424969284739432328805833206195808288095948801) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanP3_exact : (q11EdgeS005G010082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P05AtanP3 = N3.frac (162983854114823205424969284739432328805833206195808288095948801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5fbc0c99d017ccc4
  have hBridge2 : q11EdgeS005G010082P05AtanP2 = N3.frac (298375428445489814904156276790084665139201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ce3167ff62f68b5f
  have hBridge3 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge10 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298375428445489814904156276790084665139201 : Int) * (546237520173678489601 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (162983854114823205424969284739432328805833206195808288095948801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P05AtanP2 * (q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (162983854114823205424969284739432328805833206195808288095948801) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162983854114823205424969284739432328805833206195808288095948801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (162983854114823205424969284739432328805833206195808288095948801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P05AtanP2 * (q11EdgeS005G010082P05AtanDown ^ 2)) = q11EdgeS005G010082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05AtanDown ^ 2) 2 q11EdgeS005G010082P05AtanP2 q11EdgeS005G010082P05AtanP3 q11EdgeS005G010082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_066b856a9032600c : q11EdgeS005G010082P05AtanP4 = N3.frac (89027896300029612581797991315595376200084797799194068935395773639075375924706918401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanP4_exact : (q11EdgeS005G010082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P05AtanP4 = N3.frac (89027896300029612581797991315595376200084797799194068935395773639075375924706918401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_066b856a9032600c
  have hBridge2 : q11EdgeS005G010082P05AtanP3 = N3.frac (162983854114823205424969284739432328805833206195808288095948801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5fbc0c99d017ccc4
  have hBridge3 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge10 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162983854114823205424969284739432328805833206195808288095948801 : Int) * (546237520173678489601 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (89027896300029612581797991315595376200084797799194068935395773639075375924706918401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P05AtanP3 * (q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (89027896300029612581797991315595376200084797799194068935395773639075375924706918401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89027896300029612581797991315595376200084797799194068935395773639075375924706918401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (89027896300029612581797991315595376200084797799194068935395773639075375924706918401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P05AtanP3 * (q11EdgeS005G010082P05AtanDown ^ 2)) = q11EdgeS005G010082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05AtanDown ^ 2) 3 q11EdgeS005G010082P05AtanP3 q11EdgeS005G010082P05AtanP4 q11EdgeS005G010082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e7843e9e5177f8b : q11EdgeS005G010082P05AtanP5 = N3.frac (48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanP5_exact : (q11EdgeS005G010082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P05AtanP5 = N3.frac (48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4e7843e9e5177f8b
  have hBridge2 : q11EdgeS005G010082P05AtanP4 = N3.frac (89027896300029612581797991315595376200084797799194068935395773639075375924706918401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_066b856a9032600c
  have hBridge3 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge10 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89027896300029612581797991315595376200084797799194068935395773639075375924706918401 : Int) * (546237520173678489601 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P05AtanP4 * (q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P05AtanP4 * (q11EdgeS005G010082P05AtanDown ^ 2)) = q11EdgeS005G010082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05AtanDown ^ 2) 4 q11EdgeS005G010082P05AtanP4 q11EdgeS005G010082P05AtanP5 q11EdgeS005G010082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec4e8dcbb3ce8ac5 : q11EdgeS005G010082P05AtanP6 = N3.frac (26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanP6_exact : (q11EdgeS005G010082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P05AtanP6 = N3.frac (26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ec4e8dcbb3ce8ac5
  have hBridge2 : q11EdgeS005G010082P05AtanP5 = N3.frac (48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4e7843e9e5177f8b
  have hBridge3 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23371724801 : Int) * (23371724801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (546237520173678489601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P05AtanDown ^ 2) = (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanDown) := pow_two q11EdgeS005G010082P05AtanDown
  have hBridge10 : (q11EdgeS005G010082P05AtanDown ^ 2) = N3.frac (546237520173678489601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48630377301207582064985731361992216815589663594023336663865142398866920450973116438998981806480834048001 : Int) * (546237520173678489601 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P05AtanP5 * (q11EdgeS005G010082P05AtanDown ^ 2)) = N3.frac (26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P05AtanP5 * (q11EdgeS005G010082P05AtanDown ^ 2)) = q11EdgeS005G010082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P05AtanDown ^ 2) 5 q11EdgeS005G010082P05AtanP5 q11EdgeS005G010082P05AtanP6 q11EdgeS005G010082P05AtanP5_exact hBridge19
def q11EdgeS005G010082P05AtanSeries : QI := ⟨((195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Rat) / (45045 * 2 ^ 494)), ((195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G010082P05AtanShifted : QI := ⟨((195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Rat) / (45045 * 2 ^ 494)), ((195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G010082P05AtanPositive : QI := ⟨((195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Rat) / (45045 * 2 ^ 494)), ((195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G010082P05AtanValue : QI := ⟨((5828911679 : Rat) / 68719476736), ((46631293433 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ac36cbf019a090af : q11EdgeS005G010082P05AtanSeries.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc821fef88af8ce3 : q11EdgeS005G010082P05AtanSeries.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanSeries_exact : atser q11EdgeS005G010082P05AtanRatio = q11EdgeS005G010082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P05AtanRatio q11EdgeS005G010082P05AtanDown q11EdgeS005G010082P05AtanUp q11EdgeS005G010082P05AtanH0 q11EdgeS005G010082P05AtanP6 q11EdgeS005G010082P05AtanSeries
    q11EdgeS005G010082P05AtanDown_exact q11EdgeS005G010082P05AtanUp_exact q11EdgeS005G010082P05AtanH0_exact q11EdgeS005G010082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P05AtanDown = N3.frac (23371724801) (274877906944) := by simp only [q11EdgeS005G010082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P05AtanUp = N3.frac (93486899205) (1099511627776) := by simp only [q11EdgeS005G010082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P05AtanH0 = N3.frac (8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3d2b04478c8cf4c2
  have hBridge7 : q11EdgeS005G010082P05AtanP6 = N3.frac (26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ec4e8dcbb3ce8ac5
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (23371724801 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23371724801 : Int) * (8512522905552800514040780814139460071015353832061005158833374743666949511736670966828787454380117356574882054605303493 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (198952342710788968389012465679228190414498766408570583215694928723087861587470793416609020068293444903951731329268607913480029893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanH0) = N3.frac (198952342710788968389012465679228190414498766408570583215694928723087861587470793416609020068293444903951731329268607913480029893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23371724801 : Int) * (26563736702121973110774772220976829223217139974082920964592439360930341603764829348037263738278457530438096928131548413337601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (620840343888218068280149864242130012002605595340562301138687957868944255294112577045055177584100598908165282370454024642534608477542401 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanP6) = N3.frac (620840343888218068280149864242130012002605595340562301138687957868944255294112577045055177584100598908165282370454024642534608477542401) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (620840343888218068280149864242130012002605595340562301138687957868944255294112577045055177584100598908165282370454024642534608477542401 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (620840343888218068280149864242130012002605595340562301138687957868944255294112577045055177584100598908165282370454024642534608477542401 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanP6) / (13 : Rat)) = N3.frac (620840343888218068280149864242130012002605595340562301138687957868944255294112577045055177584100598908165282370454024642534608477542401) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((198952342710788968389012465679228190414498766408570583215694928723087861587470793416609020068293444903951731329268607913480029893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (620840343888218068280149864242130012002605595340562301138687957868944255294112577045055177584100598908165282370454024642534608477542401 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanH0) - ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanP6) / (13 : Rat))) = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((198952342710788968389012465679228190414498766408570583215694928723087861587470793416609020068293444903951731329268607913480029893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (620840343888218068280149864242130012002605595340562301138687957868944255294112577045055177584100598908165282370454024642534608477542401 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (195421381980413708922827744986989009279607887746477031862120500925740166758244224390866758632594007880673503631385237708506250991959103312294276911441289 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanH0) + ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanP6) / (13 : Rat))) = N3.frac (195421381980413708922827744986989009279607887746477031862120500925740166758244224390866758632594007880673503631385237708506250991959103312294276911441289) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((93486899205 : Int) * 274877906944 - (23371724801 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082P05AtanUp - q11EdgeS005G010082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((195421381980413708922827744986989009279607887746477031862120500925740166758244224390866758632594007880673503631385237708506250991959103312294276911441289 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanH0) + ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P05AtanUp - q11EdgeS005G010082P05AtanDown)) = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082P05AtanSeries.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac36cbf019a090af
  have hBridge52 : q11EdgeS005G010082P05AtanSeries.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc821fef88af8ce3
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanH0) - ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanP6) / (13 : Rat))) = q11EdgeS005G010082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanH0) + ((q11EdgeS005G010082P05AtanDown * q11EdgeS005G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P05AtanUp - q11EdgeS005G010082P05AtanDown)) = q11EdgeS005G010082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2966307513902511 : q11EdgeS005G010082P05AtanShifted.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7895c0a510ba6407 : q11EdgeS005G010082P05AtanShifted.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanShifted_exact : atanS q11EdgeS005G010082P05AtanReduced = q11EdgeS005G010082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P05AtanReduced q11EdgeS005G010082P05AtanRatio q11EdgeS005G010082P05AtanIndex q11EdgeS005G010082P05AtanSeries q11EdgeS005G010082P05AtanShifted
    q11EdgeS005G010082P05AtanIndex_exact q11EdgeS005G010082P05AtanRatio_exact q11EdgeS005G010082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P05AtanSeries.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac36cbf019a090af
  have hBridge5 : q11EdgeS005G010082P05AtanSeries.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc821fef88af8ce3
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G010082P05AtanSeries.lo) = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G010082P05AtanSeries.hi) = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G010082P05AtanShifted.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2966307513902511
  have hBridge17 : q11EdgeS005G010082P05AtanShifted.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7895c0a510ba6407
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G010082P05AtanSeries.lo) = q11EdgeS005G010082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G010082P05AtanSeries.hi) = q11EdgeS005G010082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G010082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_26b17f622bff1c96 : q11EdgeS005G010082P05AtanPositive.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74a97dca396dd211 : q11EdgeS005G010082P05AtanPositive.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P05AtanPositive_exact : atanP q11EdgeS005G010082P05AtanMagnitude = q11EdgeS005G010082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P05AtanMagnitude q11EdgeS005G010082P05AtanReduced q11EdgeS005G010082P05AtanShifted q11EdgeS005G010082P05AtanPositive
    q11EdgeS005G010082P05AtanReduced_exact q11EdgeS005G010082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P05AtanMagnitude = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (550499143903826113453 : Int) * 1 ≤ (1 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P05AtanShifted.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2966307513902511
  have hBridge10 : q11EdgeS005G010082P05AtanShifted.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7895c0a510ba6407
  have hBridge11 : q11EdgeS005G010082P05AtanPositive.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26b17f622bff1c96
  have hBridge12 : q11EdgeS005G010082P05AtanPositive.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74a97dca396dd211
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P05AtanShifted.lo = q11EdgeS005G010082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P05AtanShifted.hi = q11EdgeS005G010082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P05AtanValue_exact : atanI q11EdgeS005G010082P05AtanArgument = q11EdgeS005G010082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P05AtanArgument q11EdgeS005G010082P05AtanMagnitude q11EdgeS005G010082P05AtanPositive q11EdgeS005G010082P05AtanValue
    q11EdgeS005G010082P05AtanMagnitude_exact q11EdgeS005G010082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P05AtanArgument = N3.frac (550499143903826113453) (6474492308075000000000) := by simp only [q11EdgeS005G010082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6474492308075000000000 ≤ (550499143903826113453 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P05AtanPositive.lo = N3.frac (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26b17f622bff1c96
  have hBridge10 : q11EdgeS005G010082P05AtanPositive.hi = N3.frac (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74a97dca396dd211
  have hInt11 : 0 < ((45045 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (93262586864 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) ≤ (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1826382001469654956535940583513226203009198119369452340087783583537949008804234455325254271351248239650547740098589544767655789245919341934955891380977664 rfl
  have hInt13 : (195421381980409406499244599635775827841048689785493853805344790828993275650696192607177570432435085648292845814234804123099423745568330547457527542602359 : Int) * 1099511627776 < ((93262586864 : Int)+1) * ((45045 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 477522372478496770569436446074261356547030645693201619947761098897837660868399377873447311599069772206666176878378320835628450146415150722656351201263615 rfl
  have hBridge14 : (rdn q11EdgeS005G010082P05AtanPositive.lo) = N3.frac (93262586864) 1099511627776 := root129_rdn_cert (93262586864 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((93262586866 : Int)-1) * ((45045 * 2 ^ 494 : Nat) : Int) < (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1831112566226940952126352923411079285226832361928557894700236267465504915393318499734002556965901051843279941453430089630402172898101695371588426839097343 rfl
  have hInt17 : (195421381982509097744325064179615843898892058258474457468018756415364469223658105781783111237792617536955198339269048766794523631000131544637377530930569 : Int) * 1099511627776 ≤ (93262586866 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 472791807721210774979024106176408274329396403134096065335308414970281754279315333464699025984416960013933975523537775972882066494232797286023815743143936 rfl
  have hBridge18 : (rup q11EdgeS005G010082P05AtanPositive.hi) = N3.frac (93262586866) 1099511627776 := root129_rup_cert (93262586866 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082P05AtanValue.lo = N3.frac (5828911679) (68719476736) := by simp only [q11EdgeS005G010082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082P05AtanValue.hi = N3.frac (46631293433) (549755813888) := by simp only [q11EdgeS005G010082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (93262586864 : Int) * 68719476736 = (5828911679 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082P05AtanPositive.lo) = q11EdgeS005G010082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (93262586866 : Int) * 549755813888 = (46631293433 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082P05AtanPositive.hi) = q11EdgeS005G010082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082P05 : EV := ⟨⟨((13710802789 : Rat) / 1099511627776), ((13710802793 : Rat) / 1099511627776)⟩, ⟨((144538987867 : Rat) / 1099511627776), ((289077975751 : Rat) / 2199023255552)⟩, ⟨((5828911679 : Rat) / 68719476736), ((46631293433 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G010082P05AtU_exact : edge q11EdgeS005G010082P05U q11EdgeS005G010082Y = q11EdgeS005G010082P05 := by
  refine q11Edge082_exact q11EdgeS005G010082P05U q11EdgeS005G010082Y q11EdgeS005G010082P05LogArgument q11EdgeS005G010082P05AtanArgument q11EdgeS005G010082P05LogValue q11EdgeS005G010082P05AtanValue q11EdgeS005G010082P05
    q11EdgeS005G010082P05LogArgument_exact q11EdgeS005G010082P05AtanArgument_exact q11EdgeS005G010082P05LogValue_exact q11EdgeS005G010082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P05U = N3.frac (550499143903826113453) (5697425727756704922500) := by simp only [q11EdgeS005G010082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (5697425727756704922500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 5697425727756704922500 ≤ (550499143903826113453 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P05LogValue.lo = N3.frac (144538987867) (549755813888) := by simp only [q11EdgeS005G010082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P05LogValue.hi = N3.frac (289077975751) (1099511627776) := by simp only [q11EdgeS005G010082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (144538987867 : Int) * (1099511627776 : Int) = (144538987867 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.lo) = N3.frac (144538987867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (289077975751 : Int) * (2199023255552 : Int) = (289077975751 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.hi) = N3.frac (289077975751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P05AtanValue.lo = N3.frac (5828911679) (68719476736) := by simp only [q11EdgeS005G010082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P05AtanValue.hi = N3.frac (46631293433) (549755813888) := by simp only [q11EdgeS005G010082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((144538987867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-954972639909 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.lo) - (1 : Rat)) = N3.frac (-954972639909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (550499143903826113453 : Int) * (-954972639909 : Int) * (6264385836058636054236086927360000 : Int) = (-525711620721481307569902749595777 : Int) * 5697425727756704922500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.lo) - (1 : Rat))) = N3.frac (-525711620721481307569902749595777) (6264385836058636054236086927360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1223512858605202354342985728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (5828911679 : Int) * (1223512858605202354342985728 : Int) = (117935136969168854712265625 : Int) * 2278970291102681969 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P05AtanValue.lo) = N3.frac (117935136969168854712265625) (1223512858605202354342985728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1223512858605202354342985728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (169307725298882055519894241280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-525711620721481307569902749595777 : Int) * 1223512858605202354342985728 + (117935136969168854712265625 : Int) * 6264385836058636054236086927360000) * (169307725298882055519894241280000 : Int) = (2111250825963871042078304064979 : Int) * 6264385836058636054236086927360000 * 1223512858605202354342985728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P05AtanValue.lo)) = N3.frac (2111250825963871042078304064979) (169307725298882055519894241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((289077975751 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1909945279801 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1909945279801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (963751667085944008344013373440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (550499143903826113453 : Int) * (-1909945279801 : Int) * (963751667085944008344013373440000 : Int) = (-80878710879508009976418496558681 : Int) * 5697425727756704922500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.hi) - (1 : Rat))) = N3.frac (-80878710879508009976418496558681) (963751667085944008344013373440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (46631293433 : Int) * (9788102868841618834743885824 : Int) = (943481095773583626160859375 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P05AtanValue.hi) = N3.frac (943481095773583626160859375) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (963751667085944008344013373440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (12528771672117272108472173854720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-80878710879508009976418496558681 : Int) * 9788102868841618834743885824 + (943481095773583626160859375 : Int) * 963751667085944008344013373440000) * (12528771672117272108472173854720000 : Int) = (156232561156582911792459544737147 : Int) * 963751667085944008344013373440000 * 9788102868841618834743885824 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P05AtanValue.hi)) = N3.frac (156232561156582911792459544737147) (12528771672117272108472173854720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (169307725298882055519894241280000 : Nat) := by decide +kernel
  have hInt79 : (13710802789 : Int) * 169307725298882055519894241280000 ≤ (2111250825963871042078304064979 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2111250825963871042078304064979 : Int) * 1099511627776 < ((13710802789 : Int)+1) * 169307725298882055519894241280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P05AtanValue.lo))) = N3.frac (13710802789) 1099511627776 := root129_rdn_cert (13710802789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12528771672117272108472173854720000 : Nat) := by decide +kernel
  have hInt83 : ((13710802793 : Int)-1) * 12528771672117272108472173854720000 < (156232561156582911792459544737147 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (156232561156582911792459544737147 : Int) * 1099511627776 ≤ (13710802793 : Int) * 12528771672117272108472173854720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P05AtanValue.hi))) = N3.frac (13710802793) 1099511627776 := root129_rup_cert (13710802793 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P05.g.lo = N3.frac (13710802789) (1099511627776) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13710802789 : Int) * 1099511627776 = (13710802789 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P05AtanValue.lo))) = q11EdgeS005G010082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P05.g.hi = N3.frac (13710802793) (1099511627776) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13710802793 : Int) * 1099511627776 = (13710802793 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P05AtanValue.hi))) = q11EdgeS005G010082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P05.l.lo = N3.frac (144538987867) (1099511627776) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (144538987867 : Int) * 1099511627776 = (144538987867 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.lo) = q11EdgeS005G010082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P05.l.hi = N3.frac (289077975751) (2199023255552) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (289077975751 : Int) * 2199023255552 = (289077975751 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P05LogValue.hi) = q11EdgeS005G010082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P05.a.lo = N3.frac (5828911679) (68719476736) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (5828911679 : Int) * 68719476736 = (5828911679 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P05AtanValue.lo = q11EdgeS005G010082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P05.a.hi = N3.frac (46631293433) (549755813888) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (46631293433 : Int) * 549755813888 = (46631293433 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P05AtanValue.hi = q11EdgeS005G010082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P05_exact : edge (q11EdgeS005G010082X - pinnedEdge 5) q11EdgeS005G010082Y = q11EdgeS005G010082P05 := by
  rw [q11EdgeS005G010082P05U_exact]
  exact q11EdgeS005G010082P05AtU_exact

end Li2Lean.P0.Q11Data
end
