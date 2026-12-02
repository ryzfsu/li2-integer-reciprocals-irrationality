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

def q11EdgeS005G010082P01U : Rat := ((3399212007782178574703 : Rat) / 5697425727756704922500)
def q11EdgeS005G010082P01LogArgument : Rat := ((53473692921172890365314596440566416551538209 : Rat) / 32460659923304018715970684654735731006250000)
def q11EdgeS005G010082P01AtanArgument : Rat := ((3399212007782178574703 : Rat) / 6474492308075000000000)
theorem q11EdgeS005G010082P01U_exact : q11EdgeS005G010082X - pinnedEdge 1 = q11EdgeS005G010082P01U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (12 : Int) * 11394851455513409845000) * (5697425727756704922500 : Int) = (3399212007782178574703 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 1) = N3.frac (3399212007782178574703) (5697425727756704922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P01U = N3.frac (3399212007782178574703) (5697425727756704922500) := by simp only [q11EdgeS005G010082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3399212007782178574703 : Int) * 5697425727756704922500 = (3399212007782178574703 : Int) * 5697425727756704922500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 1) = q11EdgeS005G010082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P01LogArgument_exact : q11EdgeS005G010082P01U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P01LogArgument := by
  have hBridge1 : q11EdgeS005G010082P01U = N3.frac (3399212007782178574703) (5697425727756704922500) := by simp only [q11EdgeS005G010082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3399212007782178574703 : Int) * (3399212007782178574703 : Int) * (32460659923304018715970684654735731006250000 : Int) = (11554642273850549655108971440566416551538209 : Int) * 5697425727756704922500 * 5697425727756704922500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P01U * q11EdgeS005G010082P01U) = N3.frac (11554642273850549655108971440566416551538209) (32460659923304018715970684654735731006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01U ^ 2) = (q11EdgeS005G010082P01U * q11EdgeS005G010082P01U) := pow_two q11EdgeS005G010082P01U
  have hBridge8 : (q11EdgeS005G010082P01U ^ 2) = N3.frac (11554642273850549655108971440566416551538209) (32460659923304018715970684654735731006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11554642273850549655108971440566416551538209 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 32460659923304018715970684654735731006250000) * (32460659923304018715970684654735731006250000 : Int) = (53473692921172890365314596440566416551538209 : Int) * 32460659923304018715970684654735731006250000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P01U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (53473692921172890365314596440566416551538209) (32460659923304018715970684654735731006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P01LogArgument = N3.frac (53473692921172890365314596440566416551538209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53473692921172890365314596440566416551538209 : Int) * 32460659923304018715970684654735731006250000 = (53473692921172890365314596440566416551538209 : Int) * 32460659923304018715970684654735731006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P01U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P01AtanArgument_exact : q11EdgeS005G010082P01U / q11EdgeS005G010082Y = q11EdgeS005G010082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P01U = N3.frac (3399212007782178574703) (5697425727756704922500) := by simp only [q11EdgeS005G010082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3399212007782178574703 : Int) * 2278970291102681969 * (6474492308075000000000 : Int) = (3399212007782178574703 : Int) * 5697425727756704922500 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P01U / q11EdgeS005G010082Y) = N3.frac (3399212007782178574703) (6474492308075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P01AtanArgument = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3399212007782178574703 : Int) * 6474492308075000000000 = (3399212007782178574703 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P01U / q11EdgeS005G010082Y) = q11EdgeS005G010082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P01LogK : Int := 1
def q11EdgeS005G010082P01LogDown : Rat := ((452816942769 : Rat) / 549755813888)
def q11EdgeS005G010082P01LogUp : Rat := ((905633885539 : Rat) / 1099511627776)
def q11EdgeS005G010082P01LogY : Rat := ((-96938871119 : Rat) / 1002572756657)
theorem q11EdgeS005G010082P01LogK_exact : logRed q11EdgeS005G010082P01LogArgument = q11EdgeS005G010082P01LogK := by
  have hBridge1 : q11EdgeS005G010082P01LogArgument = N3.frac (53473692921172890365314596440566416551538209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32460659923304018715970684654735731006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2901593865045050785892023791240640450136689 : Int) * 53473692921172890365314596440566416551538209 + (-4779907114888541570068266528812814892549801 : Int) * 32460659923304018715970684654735731006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P01LogArgument.num = (53473692921172890365314596440566416551538209 : Int) ∧ q11EdgeS005G010082P01LogArgument.den = (32460659923304018715970684654735731006250000 : Nat) := N3.canonical hInt2 (2901593865045050785892023791240640450136689) (-4779907114888541570068266528812814892549801) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 53473692921172890365314596440566416551538209 := by decide +kernel
  have hInt6 : (53473692921172890365314596440566416551538209 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 53473692921172890365314596440566416551538209 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 32460659923304018715970684654735731006250000 := by decide +kernel
  have hInt9 : (32460659923304018715970684654735731006250000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 32460659923304018715970684654735731006250000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (64921319846608037431941369309471462012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53473692921172890365314596440566416551538209 : Int) * 1 * (64921319846608037431941369309471462012500000 : Int) = (53473692921172890365314596440566416551538209 : Int) * 32460659923304018715970684654735731006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P01LogArgument / pow2z (1 : Int)) = N3.frac (53473692921172890365314596440566416551538209) (64921319846608037431941369309471462012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (64921319846608037431941369309471462012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (53473692921172890365314596440566416551538209 : Int) * 3 ≤ (4 : Int) * 64921319846608037431941369309471462012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (64921319846608037431941369309471462012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 64921319846608037431941369309471462012500000 ≤ (53473692921172890365314596440566416551538209 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53473692921172890365314596440566416551538209 : Int) - (Nat.log2 32460659923304018715970684654735731006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G010082P01LogDown_exact : rdn (q11EdgeS005G010082P01LogArgument / pow2z q11EdgeS005G010082P01LogK) = q11EdgeS005G010082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogArgument = N3.frac (53473692921172890365314596440566416551538209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64921319846608037431941369309471462012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53473692921172890365314596440566416551538209 : Int) * 1 * (64921319846608037431941369309471462012500000 : Int) = (53473692921172890365314596440566416551538209 : Int) * 32460659923304018715970684654735731006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P01LogArgument / pow2z q11EdgeS005G010082P01LogK) = N3.frac (53473692921172890365314596440566416551538209) (64921319846608037431941369309471462012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64921319846608037431941369309471462012500000 : Nat) := by decide +kernel
  have hInt17 : (905633885538 : Int) * 64921319846608037431941369309471462012500000 ≤ (53473692921172890365314596440566416551538209 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (53473692921172890365314596440566416551538209 : Int) * 1099511627776 < ((905633885538 : Int)+1) * 64921319846608037431941369309471462012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P01LogArgument / pow2z q11EdgeS005G010082P01LogK)) = N3.frac (905633885538) 1099511627776 := root129_rdn_cert (905633885538 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P01LogDown = N3.frac (452816942769) (549755813888) := by simp only [q11EdgeS005G010082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (905633885538 : Int) * 549755813888 = (452816942769 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P01LogArgument / pow2z q11EdgeS005G010082P01LogK)) = q11EdgeS005G010082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P01LogUp_exact : rup (q11EdgeS005G010082P01LogArgument / pow2z q11EdgeS005G010082P01LogK) = q11EdgeS005G010082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogArgument = N3.frac (53473692921172890365314596440566416551538209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (32460659923304018715970684654735731006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64921319846608037431941369309471462012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53473692921172890365314596440566416551538209 : Int) * 1 * (64921319846608037431941369309471462012500000 : Int) = (53473692921172890365314596440566416551538209 : Int) * 32460659923304018715970684654735731006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P01LogArgument / pow2z q11EdgeS005G010082P01LogK) = N3.frac (53473692921172890365314596440566416551538209) (64921319846608037431941369309471462012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64921319846608037431941369309471462012500000 : Nat) := by decide +kernel
  have hInt17 : ((905633885539 : Int)-1) * 64921319846608037431941369309471462012500000 < (53473692921172890365314596440566416551538209 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (53473692921172890365314596440566416551538209 : Int) * 1099511627776 ≤ (905633885539 : Int) * 64921319846608037431941369309471462012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P01LogArgument / pow2z q11EdgeS005G010082P01LogK)) = N3.frac (905633885539) 1099511627776 := root129_rup_cert (905633885539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P01LogUp = N3.frac (905633885539) (1099511627776) := by simp only [q11EdgeS005G010082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (905633885539 : Int) * 1099511627776 = (905633885539 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P01LogArgument / pow2z q11EdgeS005G010082P01LogK)) = q11EdgeS005G010082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P01LogY_exact : logCoordinate q11EdgeS005G010082P01LogDown = q11EdgeS005G010082P01LogY := by
  have hBridge1 : q11EdgeS005G010082P01LogDown = N3.frac (452816942769) (549755813888) := by simp only [q11EdgeS005G010082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((452816942769 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-96938871119 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P01LogDown - (1 : Rat)) = N3.frac (-96938871119) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((452816942769 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1002572756657 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P01LogDown + (1 : Rat)) = N3.frac (1002572756657) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-96938871119 : Int) * 549755813888 * (1002572756657 : Int) = (-96938871119 : Int) * 549755813888 * (1002572756657 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P01LogDown - (1 : Rat)) / (q11EdgeS005G010082P01LogDown + (1 : Rat))) = N3.frac (-96938871119) (1002572756657) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P01LogDown = ((q11EdgeS005G010082P01LogDown - (1 : Rat)) / (q11EdgeS005G010082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P01LogDown = N3.frac (-96938871119) (1002572756657) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-96938871119 : Int) * 1002572756657 = (-96938871119 : Int) * 1002572756657 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P01LogDown = q11EdgeS005G010082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P01LogH0 : Rat := ((3566326891148127653076714395018421426191954646773192198616279085723460809331994396040504985037347253777545271863504742239212 : Rat) / 3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785)
def q11EdgeS005G010082P01LogH1 : Rat := ((1185645320513669288913089655943850244502370044939121800738510928435258604520276368515378518759518307 : Rat) / 3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465)
def q11EdgeS005G010082P01LogH2 : Rat := ((708500639756717553114038492909385859733383362076619446711408514583900296032 : Rat) / 3518832819824715297340272686458421927131125119934538214104309821387462415785)
def q11EdgeS005G010082P01LogH3 : Rat := ((100755621539671489152093838276128170088034302870575 : Rat) / 700159250810114707303378822353702112158528738802293)
def q11EdgeS005G010082P01LogH4 : Rat := ((11141247758903412346781588 : Rat) / 99510061106690797643749251)
def q11EdgeS005G010082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P01LogP1 : Rat := ((9397144733826092312161 : Rat) / 1005152132390816137815649)
def q11EdgeS005G010082P01LogP2 : Rat := ((88306329148475459330073494504237507068489921 : Rat) / 1010330809249804772443548084204476352321109291201)
def q11EdgeS005G010082P01LogP3 : Rat := ((829827355921109717248070249849546868886777020015243512825614229281 : Rat) / 1015536167337580172392575089886990455160497870110977839568343382795804449)
def q11EdgeS005G010082P01LogP4 : Rat := ((7798007767678886542100141223018086696109587382278496696845272591153371044024763278586241 : Rat) / 1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401)
def q11EdgeS005G010082P01LogP5 : Rat := ((73279007628378610571452214360186083491811222253693155177983565778634275410840223284466469519566647806931576801 : Rat) / 1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249)
def q11EdgeS005G010082P01LogP6 : Rat := ((688613440635020106505971139782497176645301604805550348080220778599651938445980038209113913017707180322068510744470205335259637776961 : Rat) / 1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601)
theorem q11EdgeS005G010082P01LogH6_exact : hsum (q11EdgeS005G010082P01LogY ^ 2) 6 0 = q11EdgeS005G010082P01LogH6 := by
  have hBridge1 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge8 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P01LogH5_exact : hsum (q11EdgeS005G010082P01LogY ^ 2) 5 1 = q11EdgeS005G010082P01LogH5 := by
  have hBridge1 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge8 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9397144733826092312161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1005152132390816137815649 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH6)) = q11EdgeS005G010082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 5 0 q11EdgeS005G010082P01LogH6 q11EdgeS005G010082P01LogH5 q11EdgeS005G010082P01LogH6_exact hBridge32
theorem q11EdgeS005G010082P01LogH4_exact : hsum (q11EdgeS005G010082P01LogY ^ 2) 4 2 = q11EdgeS005G010082P01LogH4 := by
  have hBridge1 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge8 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogH4 = N3.frac (11141247758903412346781588) (99510061106690797643749251) := by simp only [q11EdgeS005G010082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11056673456298977515972139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9397144733826092312161 : Int) * (1 : Int) * (11056673456298977515972139 : Int) = (9397144733826092312161 : Int) * 1005152132390816137815649 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH5) = N3.frac (9397144733826092312161) (11056673456298977515972139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11056673456298977515972139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (99510061106690797643749251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11056673456298977515972139 + (9397144733826092312161 : Int) * 9) * (99510061106690797643749251 : Int) = (11141247758903412346781588 : Int) * 9 * 11056673456298977515972139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH5)) = N3.frac (11141247758903412346781588) (99510061106690797643749251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99510061106690797643749251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99510061106690797643749251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11141247758903412346781588 : Int) * 99510061106690797643749251 = (11141247758903412346781588 : Int) * 99510061106690797643749251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH5)) = q11EdgeS005G010082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 4 1 q11EdgeS005G010082P01LogH5 q11EdgeS005G010082P01LogH4 q11EdgeS005G010082P01LogH5_exact hBridge32
theorem q11EdgeS005G010082P01LogH3_exact : hsum (q11EdgeS005G010082P01LogY ^ 2) 3 3 = q11EdgeS005G010082P01LogH3 := by
  have hBridge1 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge8 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogH3 = N3.frac (100755621539671489152093838276128170088034302870575) (700159250810114707303378822353702112158528738802293) := by simp only [q11EdgeS005G010082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P01LogH4 = N3.frac (11141247758903412346781588) (99510061106690797643749251) := by simp only [q11EdgeS005G010082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99510061106690797643749251 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (100022750115730672471911260336243158879789819828899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9397144733826092312161 : Int) * (11141247758903412346781588 : Int) * (100022750115730672471911260336243158879789819828899 : Int) = (104695917705830954311796848555001601177783291668 : Int) * 1005152132390816137815649 * 99510061106690797643749251 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH4) = N3.frac (104695917705830954311796848555001601177783291668) (100022750115730672471911260336243158879789819828899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (100022750115730672471911260336243158879789819828899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (700159250810114707303378822353702112158528738802293 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 100022750115730672471911260336243158879789819828899 + (104695917705830954311796848555001601177783291668 : Int) * 7) * (700159250810114707303378822353702112158528738802293 : Int) = (100755621539671489152093838276128170088034302870575 : Int) * 7 * 100022750115730672471911260336243158879789819828899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH4)) = N3.frac (100755621539671489152093838276128170088034302870575) (700159250810114707303378822353702112158528738802293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (700159250810114707303378822353702112158528738802293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (700159250810114707303378822353702112158528738802293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (100755621539671489152093838276128170088034302870575 : Int) * 700159250810114707303378822353702112158528738802293 = (100755621539671489152093838276128170088034302870575 : Int) * 700159250810114707303378822353702112158528738802293 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH4)) = q11EdgeS005G010082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 3 2 q11EdgeS005G010082P01LogH4 q11EdgeS005G010082P01LogH3 q11EdgeS005G010082P01LogH4_exact hBridge32
theorem q11EdgeS005G010082P01LogH2_exact : hsum (q11EdgeS005G010082P01LogY ^ 2) 2 4 = q11EdgeS005G010082P01LogH2 := by
  have hBridge1 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge8 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogH2 = N3.frac (708500639756717553114038492909385859733383362076619446711408514583900296032) (3518832819824715297340272686458421927131125119934538214104309821387462415785) := by simp only [q11EdgeS005G010082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P01LogH3 = N3.frac (100755621539671489152093838276128170088034302870575) (700159250810114707303378822353702112158528738802293) := by simp only [q11EdgeS005G010082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (700159250810114707303378822353702112158528738802293 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (703766563964943059468054537291684385426225023986907642820861964277492483157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9397144733826092312161 : Int) * (100755621539671489152093838276128170088034302870575 : Int) * (703766563964943059468054537291684385426225023986907642820861964277492483157 : Int) = (946815158354898729196791123540294861431667617942360778109310061281562575 : Int) * 1005152132390816137815649 * 700159250810114707303378822353702112158528738802293 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH3) = N3.frac (946815158354898729196791123540294861431667617942360778109310061281562575) (703766563964943059468054537291684385426225023986907642820861964277492483157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (703766563964943059468054537291684385426225023986907642820861964277492483157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3518832819824715297340272686458421927131125119934538214104309821387462415785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 703766563964943059468054537291684385426225023986907642820861964277492483157 + (946815158354898729196791123540294861431667617942360778109310061281562575 : Int) * 5) * (3518832819824715297340272686458421927131125119934538214104309821387462415785 : Int) = (708500639756717553114038492909385859733383362076619446711408514583900296032 : Int) * 5 * 703766563964943059468054537291684385426225023986907642820861964277492483157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH3)) = N3.frac (708500639756717553114038492909385859733383362076619446711408514583900296032) (3518832819824715297340272686458421927131125119934538214104309821387462415785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3518832819824715297340272686458421927131125119934538214104309821387462415785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3518832819824715297340272686458421927131125119934538214104309821387462415785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (708500639756717553114038492909385859733383362076619446711408514583900296032 : Int) * 3518832819824715297340272686458421927131125119934538214104309821387462415785 = (708500639756717553114038492909385859733383362076619446711408514583900296032 : Int) * 3518832819824715297340272686458421927131125119934538214104309821387462415785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH3)) = q11EdgeS005G010082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 2 3 q11EdgeS005G010082P01LogH3 q11EdgeS005G010082P01LogH2 q11EdgeS005G010082P01LogH3_exact hBridge32
theorem q11EdgeS005G010082P01LogH1_exact : hsum (q11EdgeS005G010082P01LogY ^ 2) 1 5 = q11EdgeS005G010082P01LogH1 := by
  have hBridge1 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge8 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogH1 = N3.frac (1185645320513669288913089655943850244502370044939121800738510928435258604520276368515378518759518307) (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465) := by simp only [q11EdgeS005G010082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P01LogH2 = N3.frac (708500639756717553114038492909385859733383362076619446711408514583900296032) (3518832819824715297340272686458421927131125119934538214104309821387462415785) := by simp only [q11EdgeS005G010082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3518832819824715297340272686458421927131125119934538214104309821387462415785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9397144733826092312161 : Int) * (708500639756717553114038492909385859733383362076619446711408514583900296032 : Int) * (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 : Int) = (6657883055802255687278409095986483562374110613933805864686769095005776340963886283830567253645152 : Int) * 1005152132390816137815649 * 3518832819824715297340272686458421927131125119934538214104309821387462415785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH2) = N3.frac (6657883055802255687278409095986483562374110613933805864686769095005776340963886283830567253645152) (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 + (6657883055802255687278409095986483562374110613933805864686769095005776340963886283830567253645152 : Int) * 3) * (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 : Int) = (1185645320513669288913089655943850244502370044939121800738510928435258604520276368515378518759518307 : Int) * 3 * 3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH2)) = N3.frac (1185645320513669288913089655943850244502370044939121800738510928435258604520276368515378518759518307) (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1185645320513669288913089655943850244502370044939121800738510928435258604520276368515378518759518307 : Int) * 3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 = (1185645320513669288913089655943850244502370044939121800738510928435258604520276368515378518759518307 : Int) * 3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH2)) = q11EdgeS005G010082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 1 4 q11EdgeS005G010082P01LogH2 q11EdgeS005G010082P01LogH1 q11EdgeS005G010082P01LogH2_exact hBridge32
theorem q11EdgeS005G010082P01LogH0_exact : hsum (q11EdgeS005G010082P01LogY ^ 2) 0 6 = q11EdgeS005G010082P01LogH0 := by
  have hBridge1 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge8 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P01LogH0 = N3.frac (3566326891148127653076714395018421426191954646773192198616279085723460809331994396040504985037347253777545271863504742239212) (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785) := by simp only [q11EdgeS005G010082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P01LogH1 = N3.frac (1185645320513669288913089655943850244502370044939121800738510928435258604520276368515378518759518307) (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465) := by simp only [q11EdgeS005G010082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9397144733826092312161 : Int) * (1185645320513669288913089655943850244502370044939121800738510928435258604520276368515378518759518307 : Int) * (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 : Int) = (11141680679850576697039502742193845425323156099086329784723558086265208737187894650502781668535946695690288822756238231427 : Int) * 1005152132390816137815649 * 3536962312373601099677433740543591282819987802975563984621472478020758484537937446694643854517619465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH1) = N3.frac (11141680679850576697039502742193845425323156099086329784723558086265208737187894650502781668535946695690288822756238231427) (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 + (11141680679850576697039502742193845425323156099086329784723558086265208737187894650502781668535946695690288822756238231427 : Int) * 1) * (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 : Int) = (3566326891148127653076714395018421426191954646773192198616279085723460809331994396040504985037347253777545271863504742239212 : Int) * 1 * 3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH1)) = N3.frac (3566326891148127653076714395018421426191954646773192198616279085723460809331994396040504985037347253777545271863504742239212) (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3566326891148127653076714395018421426191954646773192198616279085723460809331994396040504985037347253777545271863504742239212 : Int) * 3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 = (3566326891148127653076714395018421426191954646773192198616279085723460809331994396040504985037347253777545271863504742239212 : Int) * 3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P01LogY ^ 2) * q11EdgeS005G010082P01LogH1)) = q11EdgeS005G010082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 0 5 q11EdgeS005G010082P01LogH1 q11EdgeS005G010082P01LogH0 q11EdgeS005G010082P01LogH1_exact hBridge32
theorem q11EdgeS005G010082P01LogP0_exact : (q11EdgeS005G010082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P01LogP0 := by
  have hBridge1 : q11EdgeS005G010082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P01LogP1_exact : (q11EdgeS005G010082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P01LogP1 := by
  have hBridge1 : q11EdgeS005G010082P01LogP1 = N3.frac (9397144733826092312161) (1005152132390816137815649) := by simp only [q11EdgeS005G010082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge10 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9397144733826092312161 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1 * 1005152132390816137815649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P01LogP0 * (q11EdgeS005G010082P01LogY ^ 2)) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9397144733826092312161 : Int) * 1005152132390816137815649 = (9397144733826092312161 : Int) * 1005152132390816137815649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P01LogP0 * (q11EdgeS005G010082P01LogY ^ 2)) = q11EdgeS005G010082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 0 q11EdgeS005G010082P01LogP0 q11EdgeS005G010082P01LogP1 q11EdgeS005G010082P01LogP0_exact hBridge19
theorem q11EdgeS005G010082P01LogP2_exact : (q11EdgeS005G010082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P01LogP2 := by
  have hBridge1 : q11EdgeS005G010082P01LogP2 = N3.frac (88306329148475459330073494504237507068489921) (1010330809249804772443548084204476352321109291201) := by simp only [q11EdgeS005G010082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P01LogP1 = N3.frac (9397144733826092312161) (1005152132390816137815649) := by simp only [q11EdgeS005G010082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge10 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge9.trans hBridge8
  have hInt11 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1010330809249804772443548084204476352321109291201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9397144733826092312161 : Int) * (9397144733826092312161 : Int) * (1010330809249804772443548084204476352321109291201 : Int) = (88306329148475459330073494504237507068489921 : Int) * 1005152132390816137815649 * 1005152132390816137815649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P01LogP1 * (q11EdgeS005G010082P01LogY ^ 2)) = N3.frac (88306329148475459330073494504237507068489921) (1010330809249804772443548084204476352321109291201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010330809249804772443548084204476352321109291201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1010330809249804772443548084204476352321109291201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (88306329148475459330073494504237507068489921 : Int) * 1010330809249804772443548084204476352321109291201 = (88306329148475459330073494504237507068489921 : Int) * 1010330809249804772443548084204476352321109291201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P01LogP1 * (q11EdgeS005G010082P01LogY ^ 2)) = q11EdgeS005G010082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 1 q11EdgeS005G010082P01LogP1 q11EdgeS005G010082P01LogP2 q11EdgeS005G010082P01LogP1_exact hBridge19
theorem q11EdgeS005G010082P01LogP3_exact : (q11EdgeS005G010082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P01LogP3 := by
  have hBridge1 : q11EdgeS005G010082P01LogP3 = N3.frac (829827355921109717248070249849546868886777020015243512825614229281) (1015536167337580172392575089886990455160497870110977839568343382795804449) := by simp only [q11EdgeS005G010082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P01LogP2 = N3.frac (88306329148475459330073494504237507068489921) (1010330809249804772443548084204476352321109291201) := by simp only [q11EdgeS005G010082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge10 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge9.trans hBridge8
  have hInt11 : (1010330809249804772443548084204476352321109291201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1015536167337580172392575089886990455160497870110977839568343382795804449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88306329148475459330073494504237507068489921 : Int) * (9397144733826092312161 : Int) * (1015536167337580172392575089886990455160497870110977839568343382795804449 : Int) = (829827355921109717248070249849546868886777020015243512825614229281 : Int) * 1010330809249804772443548084204476352321109291201 * 1005152132390816137815649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P01LogP2 * (q11EdgeS005G010082P01LogY ^ 2)) = N3.frac (829827355921109717248070249849546868886777020015243512825614229281) (1015536167337580172392575089886990455160497870110977839568343382795804449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1015536167337580172392575089886990455160497870110977839568343382795804449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1015536167337580172392575089886990455160497870110977839568343382795804449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (829827355921109717248070249849546868886777020015243512825614229281 : Int) * 1015536167337580172392575089886990455160497870110977839568343382795804449 = (829827355921109717248070249849546868886777020015243512825614229281 : Int) * 1015536167337580172392575089886990455160497870110977839568343382795804449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P01LogP2 * (q11EdgeS005G010082P01LogY ^ 2)) = q11EdgeS005G010082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 2 q11EdgeS005G010082P01LogP2 q11EdgeS005G010082P01LogP3 q11EdgeS005G010082P01LogP2_exact hBridge19
theorem q11EdgeS005G010082P01LogP4_exact : (q11EdgeS005G010082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P01LogP4 := by
  have hBridge1 : q11EdgeS005G010082P01LogP4 = N3.frac (7798007767678886542100141223018086696109587382278496696845272591153371044024763278586241) (1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401) := by simp only [q11EdgeS005G010082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P01LogP3 = N3.frac (829827355921109717248070249849546868886777020015243512825614229281) (1015536167337580172392575089886990455160497870110977839568343382795804449) := by simp only [q11EdgeS005G010082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge10 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge9.trans hBridge8
  have hInt11 : (1015536167337580172392575089886990455160497870110977839568343382795804449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (829827355921109717248070249849546868886777020015243512825614229281 : Int) * (9397144733826092312161 : Int) * (1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401 : Int) = (7798007767678886542100141223018086696109587382278496696845272591153371044024763278586241 : Int) * 1015536167337580172392575089886990455160497870110977839568343382795804449 * 1005152132390816137815649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P01LogP3 * (q11EdgeS005G010082P01LogY ^ 2)) = N3.frac (7798007767678886542100141223018086696109587382278496696845272591153371044024763278586241) (1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7798007767678886542100141223018086696109587382278496696845272591153371044024763278586241 : Int) * 1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401 = (7798007767678886542100141223018086696109587382278496696845272591153371044024763278586241 : Int) * 1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P01LogP3 * (q11EdgeS005G010082P01LogY ^ 2)) = q11EdgeS005G010082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 3 q11EdgeS005G010082P01LogP3 q11EdgeS005G010082P01LogP4 q11EdgeS005G010082P01LogP3_exact hBridge19
theorem q11EdgeS005G010082P01LogP5_exact : (q11EdgeS005G010082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P01LogP5 := by
  have hBridge1 : q11EdgeS005G010082P01LogP5 = N3.frac (73279007628378610571452214360186083491811222253693155177983565778634275410840223284466469519566647806931576801) (1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249) := by simp only [q11EdgeS005G010082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P01LogP4 = N3.frac (7798007767678886542100141223018086696109587382278496696845272591153371044024763278586241) (1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401) := by simp only [q11EdgeS005G010082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge10 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge9.trans hBridge8
  have hInt11 : (1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7798007767678886542100141223018086696109587382278496696845272591153371044024763278586241 : Int) * (9397144733826092312161 : Int) * (1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249 : Int) = (73279007628378610571452214360186083491811222253693155177983565778634275410840223284466469519566647806931576801 : Int) * 1020768344119365396732304109824990269212117692056439822401579358736149634787283534399608616022401 * 1005152132390816137815649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P01LogP4 * (q11EdgeS005G010082P01LogY ^ 2)) = N3.frac (73279007628378610571452214360186083491811222253693155177983565778634275410840223284466469519566647806931576801) (1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73279007628378610571452214360186083491811222253693155177983565778634275410840223284466469519566647806931576801 : Int) * 1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249 = (73279007628378610571452214360186083491811222253693155177983565778634275410840223284466469519566647806931576801 : Int) * 1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P01LogP4 * (q11EdgeS005G010082P01LogY ^ 2)) = q11EdgeS005G010082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 4 q11EdgeS005G010082P01LogP4 q11EdgeS005G010082P01LogP5 q11EdgeS005G010082P01LogP4_exact hBridge19
theorem q11EdgeS005G010082P01LogP6_exact : (q11EdgeS005G010082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P01LogP6 := by
  have hBridge1 : q11EdgeS005G010082P01LogP6 = N3.frac (688613440635020106505971139782497176645301604805550348080220778599651938445980038209113913017707180322068510744470205335259637776961) (1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601) := by simp only [q11EdgeS005G010082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P01LogP5 = N3.frac (73279007628378610571452214360186083491811222253693155177983565778634275410840223284466469519566647806931576801) (1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249) := by simp only [q11EdgeS005G010082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge10 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge9.trans hBridge8
  have hInt11 : (1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73279007628378610571452214360186083491811222253693155177983565778634275410840223284466469519566647806931576801 : Int) * (9397144733826092312161 : Int) * (1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601 : Int) = (688613440635020106505971139782497176645301604805550348080220778599651938445980038209113913017707180322068510744470205335259637776961 : Int) * 1026027477768622532865707039617958897768147616356163309908096833372928023259684415985570621462860406084229432334992353249 * 1005152132390816137815649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P01LogP5 * (q11EdgeS005G010082P01LogY ^ 2)) = N3.frac (688613440635020106505971139782497176645301604805550348080220778599651938445980038209113913017707180322068510744470205335259637776961) (1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (688613440635020106505971139782497176645301604805550348080220778599651938445980038209113913017707180322068510744470205335259637776961 : Int) * 1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601 = (688613440635020106505971139782497176645301604805550348080220778599651938445980038209113913017707180322068510744470205335259637776961 : Int) * 1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P01LogP5 * (q11EdgeS005G010082P01LogY ^ 2)) = q11EdgeS005G010082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01LogY ^ 2) 5 q11EdgeS005G010082P01LogP5 q11EdgeS005G010082P01LogP6 q11EdgeS005G010082P01LogP5_exact hBridge19
def q11EdgeS005G010082P01LogPositive : QI := ⟨((137208308817 : Rat) / 274877906944), ((274416617635 : Rat) / 549755813888)⟩
theorem q11EdgeS005G010082P01LogPositive_exact : logPos q11EdgeS005G010082P01LogArgument q11EdgeS005G010082P01LogK = q11EdgeS005G010082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P01LogArgument q11EdgeS005G010082P01LogK q11EdgeS005G010082P01LogDown q11EdgeS005G010082P01LogUp q11EdgeS005G010082P01LogY q11EdgeS005G010082P01LogH0 q11EdgeS005G010082P01LogP6 q11EdgeS005G010082P01LogPositive
    q11EdgeS005G010082P01LogDown_exact q11EdgeS005G010082P01LogUp_exact q11EdgeS005G010082P01LogY_exact q11EdgeS005G010082P01LogH0_exact q11EdgeS005G010082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P01LogDown = N3.frac (452816942769) (549755813888) := by simp only [q11EdgeS005G010082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P01LogUp = N3.frac (905633885539) (1099511627776) := by simp only [q11EdgeS005G010082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P01LogY = N3.frac (-96938871119) (1002572756657) := by simp only [q11EdgeS005G010082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P01LogH0 = N3.frac (3566326891148127653076714395018421426191954646773192198616279085723460809331994396040504985037347253777545271863504742239212) (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785) := by simp only [q11EdgeS005G010082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P01LogP6 = N3.frac (688613440635020106505971139782497176645301604805550348080220778599651938445980038209113913017707180322068510744470205335259637776961) (1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601) := by simp only [q11EdgeS005G010082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (452816942769 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1002572756657 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-96938871119 : Int) * 1 < (0 : Int) * 1002572756657 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082P01LogY) = N3.frac (96938871119) (1002572756657) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-96938871119) (1002572756657))
  have hInt18 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-96938871119 : Int) * (3566326891148127653076714395018421426191954646773192198616279085723460809331994396040504985037347253777545271863504742239212 : Int) * (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 : Int) = (-345715702869232288499763560558662810264450062458239647765879728426281720270481637241000756648212428835590047005364103167572287536118228 : Int) * 1002572756657 * 3555185210468277076379674892276227580766631490674105868831555527637195600594806501390002203368811307081854983040748504007785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0) = N3.frac (-345715702869232288499763560558662810264450062458239647765879728426281720270481637241000756648212428835590047005364103167572287536118228) (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-345715702869232288499763560558662810264450062458239647765879728426281720270481637241000756648212428835590047005364103167572287536118228 : Int) * (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 : Int) = (-691431405738464576999527121117325620528900124916479295531759456852563440540963274482001513296424857671180094010728206335144575072236456 : Int) * 1 * 3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) = N3.frac (-691431405738464576999527121117325620528900124916479295531759456852563440540963274482001513296424857671180094010728206335144575072236456) (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1033967026376280409041397286518738572550794709120626870867959389228676179700272319812826830165117337403608703833140356107908890409363257688499849756797551857 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (96938871119 : Int) * (688613440635020106505971139782497176645301604805550348080220778599651938445980038209113913017707180322068510744470205335259637776961 : Int) * (1033967026376280409041397286518738572550794709120626870867959389228676179700272319812826830165117337403608703833140356107908890409363257688499849756797551857 : Int) = (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359 : Int) * 1002572756657 * 1031313707170701637767470224879630216886601351678989552370065852179951830665987064848262571938279188228968070190317772800989730543917757048193601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) = N3.frac (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359) (1033967026376280409041397286518738572550794709120626870867959389228676179700272319812826830165117337403608703833140356107908890409363257688499849756797551857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1002572756657 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-96938871119 : Int) * (-96938871119 : Int) * (1005152132390816137815649 : Int) = (9397144733826092312161 : Int) * 1002572756657 * 1002572756657 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) = N3.frac (9397144733826092312161) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082P01LogY ^ 2) = (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogY) := pow_two q11EdgeS005G010082P01LogY
  have hBridge39 : (q11EdgeS005G010082P01LogY ^ 2) = N3.frac (9397144733826092312161) (1005152132390816137815649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1005152132390816137815649 - (9397144733826092312161 : Int) * 1) * (1005152132390816137815649 : Int) = (995754987656990045503488 : Int) * 1 * 1005152132390816137815649 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2)) = N3.frac (995754987656990045503488) (1005152132390816137815649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1033967026376280409041397286518738572550794709120626870867959389228676179700272319812826830165117337403608703833140356107908890409363257688499849756797551857 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1005152132390816137815649 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1024300491845083841831680598937874288751008037630902499555183516815139547716035369068191022974117896735644991452001630750756326319374029163600730746607632384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (995754987656990045503488 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359 : Int) * 1005152132390816137815649 * (1024300491845083841831680598937874288751008037630902499555183516815139547716035369068191022974117896735644991452001630750756326319374029163600730746607632384 : Int) = (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359 : Int) * 1033967026376280409041397286518738572550794709120626870867959389228676179700272319812826830165117337403608703833140356107908890409363257688499849756797551857 * (995754987656990045503488 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))) = N3.frac (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359) (1024300491845083841831680598937874288751008037630902499555183516815139547716035369068191022974117896735644991452001630750756326319374029163600730746607632384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1024300491845083841831680598937874288751008037630902499555183516815139547716035369068191022974117896735644991452001630750756326319374029163600730746607632384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359 : Int) * (512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192 : Int) = (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359 : Int) * 1 * 1024300491845083841831680598937874288751008037630902499555183516815139547716035369068191022974117896735644991452001630750756326319374029163600730746607632384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2)))) = N3.frac (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359) (512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G010082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G010082P01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((905633885539 : Int) * 549755813888 - (452816942769 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082P01LogUp - q11EdgeS005G010082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (905633885538 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (452816942769 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (905633885538 : Int) = (1 : Int) * 1099511627776 * (452816942769 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P01LogUp - q11EdgeS005G010082P01LogDown) / q11EdgeS005G010082P01LogDown) = N3.frac (1) (905633885538) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (65725948226726213184199505098513600194856349081316243721457608995638120978445602848542257307505898373870553618170104639840197605493166871331046889573989744640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-691431405738464576999527121117325620528900124916479295531759456852563440540963274482001513296424857671180094010728206335144575072236456 : Int) * 512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192 - (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359 : Int) * 3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745) * (65725948226726213184199505098513600194856349081316243721457608995638120978445602848542257307505898373870553618170104639840197605493166871331046889573989744640 : Int) = (-12749930942355975409576236524554586166282120915539425217976245565331113916261239958349710383827710597684751044665659103326064609735276022262314721725053333637 : Int) * 3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 * 512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) = N3.frac (-12749930942355975409576236524554586166282120915539425217976245565331113916261239958349710383827710597684751044665659103326064609735276022262314721725053333637) (65725948226726213184199505098513600194856349081316243721457608995638120978445602848542257307505898373870553618170104639840197605493166871331046889573989744640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (65725948226726213184199505098513600194856349081316243721457608995638120978445602848542257307505898373870553618170104639840197605493166871331046889573989744640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6268114874527570074481916913844451922879824550754188892503510379375278566212234768728471499205198132884078370873461212142963181065861403592209519345664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12749930942355975409576236524554586166282120915539425217976245565331113916261239958349710383827710597684751044665659103326064609735276022262314721725053333637 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 65725948226726213184199505098513600194856349081316243721457608995638120978445602848542257307505898373870553618170104639840197605493166871331046889573989744640) * (6268114874527570074481916913844451922879824550754188892503510379375278566212234768728471499205198132884078370873461212142963181065861403592209519345664000000000000000000000 : Int) = (3128797985136817580000915804123595685794398773494910210032404840829643857169986791053154397433708815477488371116375921412986004548039617301227292907486528056161807449114763 : Int) * 65725948226726213184199505098513600194856349081316243721457608995638120978445602848542257307505898373870553618170104639840197605493166871331046889573989744640 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) + ((q11EdgeS005G010082P01LogK : Rat) * L2.lo)) = N3.frac (3128797985136817580000915804123595685794398773494910210032404840829643857169986791053154397433708815477488371116375921412986004548039617301227292907486528056161807449114763) (6268114874527570074481916913844451922879824550754188892503510379375278566212234768728471499205198132884078370873461212142963181065861403592209519345664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-691431405738464576999527121117325620528900124916479295531759456852563440540963274482001513296424857671180094010728206335144575072236456 : Int) * 512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192 + (66753409572529371622555989723309027498800269045129116248414111129737492559273380067599989185213292718121892274546463976930200212863446046489359 : Int) * 3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745) * (197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920 : Int) = (-38249792827016526103357861957514390386759414795444199446763987276482062883213822005778490648831079801381638898604023452926793051943591812623039311719363194481 : Int) * 3564331836885377282315251198314827003157895847005203508123114680932589343057047902976080211290773084198326696692275211823733820038574745 * 512150245922541920915840299468937144375504018815451249777591758407569773858017684534095511487058948367822495726000815375378163159687014581800365373303816192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) = N3.frac (-38249792827016526103357861957514390386759414795444199446763987276482062883213822005778490648831079801381638898604023452926793051943591812623039311719363194481) (197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (905633885538 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-38249792827016526103357861957514390386759414795444199446763987276482062883213822005778490648831079801381638898604023452926793051943591812623039311719363194481 : Int) * 905633885538 + (1 : Int) * 197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920) * (197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920 : Int) = (-38249792826798802531140769663424927445478888682868756227036889411817696690911415662538979247507166619831180013723115114577039687881520214064108424775696854641 : Int) * 197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920 * 905633885538 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) + ((q11EdgeS005G010082P01LogUp - q11EdgeS005G010082P01LogDown) / q11EdgeS005G010082P01LogDown)) = N3.frac (-38249792826798802531140769663424927445478888682868756227036889411817696690911415662538979247507166619831180013723115114577039687881520214064108424775696854641) (197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (18804344623582710223445750741533355768639473652262566677510531138125835698636704306185414497615594398652235112620383636428889543197584210776628558036992000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-38249792826798802531140769663424927445478888682868756227036889411817696690911415662538979247507166619831180013723115114577039687881520214064108424775696854641 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920) * (18804344623582710223445750741533355768639473652262566677510531138125835698636704306185414497615594398652235112620383636428889543197584210776628558036992000000000000000000000 : Int) = (9386393955436118375854141851583491686606073115208723953182657669329942026549621498294605162641025698539007690348446830336481302578713785093298686013103528611615261354600031 : Int) * 197177844680178639552598515295540800584569047243948731164372826986914362935336808545626771922517695121611660854510313919520592816479500613993140668721969233920 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) + ((q11EdgeS005G010082P01LogUp - q11EdgeS005G010082P01LogDown) / q11EdgeS005G010082P01LogDown)) + ((q11EdgeS005G010082P01LogK : Rat) * L2.hi)) = N3.frac (9386393955436118375854141851583491686606073115208723953182657669329942026549621498294605162641025698539007690348446830336481302578713785093298686013103528611615261354600031) (18804344623582710223445750741533355768639473652262566677510531138125835698636704306185414497615594398652235112620383636428889543197584210776628558036992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6268114874527570074481916913844451922879824550754188892503510379375278566212234768728471499205198132884078370873461212142963181065861403592209519345664000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (548833235268 : Int) * 6268114874527570074481916913844451922879824550754188892503510379375278566212234768728471499205198132884078370873461212142963181065861403592209519345664000000000000000000000 ≤ (3128797985136817580000915804123595685794398773494910210032404840829643857169986791053154397433708815477488371116375921412986004548039617301227292907486528056161807449114763 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3128797985136817580000915804123595685794398773494910210032404840829643857169986791053154397433708815477488371116375921412986004548039617301227292907486528056161807449114763 : Int) * 1099511627776 < ((548833235268 : Int)+1) * 6268114874527570074481916913844451922879824550754188892503510379375278566212234768728471499205198132884078370873461212142963181065861403592209519345664000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) + ((q11EdgeS005G010082P01LogK : Rat) * L2.lo))) = N3.frac (548833235268) 1099511627776 := root129_rdn_cert (548833235268 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18804344623582710223445750741533355768639473652262566677510531138125835698636704306185414497615594398652235112620383636428889543197584210776628558036992000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((548833235270 : Int)-1) * 18804344623582710223445750741533355768639473652262566677510531138125835698636704306185414497615594398652235112620383636428889543197584210776628558036992000000000000000000000 < (9386393955436118375854141851583491686606073115208723953182657669329942026549621498294605162641025698539007690348446830336481302578713785093298686013103528611615261354600031 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (9386393955436118375854141851583491686606073115208723953182657669329942026549621498294605162641025698539007690348446830336481302578713785093298686013103528611615261354600031 : Int) * 1099511627776 ≤ (548833235270 : Int) * 18804344623582710223445750741533355768639473652262566677510531138125835698636704306185414497615594398652235112620383636428889543197584210776628558036992000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) + ((q11EdgeS005G010082P01LogUp - q11EdgeS005G010082P01LogDown) / q11EdgeS005G010082P01LogDown)) + ((q11EdgeS005G010082P01LogK : Rat) * L2.hi))) = N3.frac (548833235270) 1099511627776 := root129_rup_cert (548833235270 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082P01LogPositive.lo = N3.frac (137208308817) (274877906944) := by simp only [q11EdgeS005G010082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082P01LogPositive.hi = N3.frac (274416617635) (549755813888) := by simp only [q11EdgeS005G010082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (548833235268 : Int) * 274877906944 = (137208308817 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) + ((q11EdgeS005G010082P01LogK : Rat) * L2.lo))) = q11EdgeS005G010082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (548833235270 : Int) * 549755813888 = (274416617635 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082P01LogY * q11EdgeS005G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P01LogY) * q11EdgeS005G010082P01LogP6) / ((1 : Rat) - (q11EdgeS005G010082P01LogY ^ 2))))) + ((q11EdgeS005G010082P01LogUp - q11EdgeS005G010082P01LogDown) / q11EdgeS005G010082P01LogDown)) + ((q11EdgeS005G010082P01LogK : Rat) * L2.hi))) = q11EdgeS005G010082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082P01LogValue : QI := ⟨((137208308817 : Rat) / 274877906944), ((274416617635 : Rat) / 549755813888)⟩
theorem q11EdgeS005G010082P01LogValue_exact : logI q11EdgeS005G010082P01LogArgument = q11EdgeS005G010082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P01LogArgument q11EdgeS005G010082P01LogK q11EdgeS005G010082P01LogPositive q11EdgeS005G010082P01LogValue q11EdgeS005G010082P01LogK_exact q11EdgeS005G010082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P01LogArgument = N3.frac (53473692921172890365314596440566416551538209) (32460659923304018715970684654735731006250000) := by simp only [q11EdgeS005G010082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (32460659923304018715970684654735731006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 32460659923304018715970684654735731006250000 < (53473692921172890365314596440566416551538209 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P01LogPositive.lo = N3.frac (137208308817) (274877906944) := by simp only [q11EdgeS005G010082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P01LogPositive.hi = N3.frac (274416617635) (549755813888) := by simp only [q11EdgeS005G010082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P01LogValue.lo = N3.frac (137208308817) (274877906944) := by simp only [q11EdgeS005G010082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P01LogValue.hi = N3.frac (274416617635) (549755813888) := by simp only [q11EdgeS005G010082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137208308817 : Int) * 274877906944 = (137208308817 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P01LogPositive.lo = q11EdgeS005G010082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (274416617635 : Int) * 549755813888 = (274416617635 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P01LogPositive.hi = q11EdgeS005G010082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P01AtanMagnitude : Rat := ((3399212007782178574703 : Rat) / 6474492308075000000000)
def q11EdgeS005G010082P01AtanReduced : Rat := ((3399212007782178574703 : Rat) / 6474492308075000000000)
def q11EdgeS005G010082P01AtanRatio : Rat := ((323931707489357149406 : Rat) / 16348196623932178574703)
def q11EdgeS005G010082P01AtanDown : Rat := ((21786297729 : Rat) / 1099511627776)
def q11EdgeS005G010082P01AtanUp : Rat := ((10893148865 : Rat) / 549755813888)
def q11EdgeS005G010082P01AtanIndex : Nat := 2
theorem q11EdgeS005G010082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P01AtanArgument = q11EdgeS005G010082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P01AtanArgument = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 6474492308075000000000 ≤ (3399212007782178574703 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P01AtanMagnitude = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3399212007782178574703 : Int) * 6474492308075000000000 = (3399212007782178574703 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P01AtanArgument = q11EdgeS005G010082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P01AtanMagnitude = q11EdgeS005G010082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P01AtanMagnitude = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3399212007782178574703 : Int) * 1 ≤ (1 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P01AtanReduced = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3399212007782178574703 : Int) * 6474492308075000000000 = (3399212007782178574703 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P01AtanMagnitude = q11EdgeS005G010082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P01AtanIndex_exact : atIdx q11EdgeS005G010082P01AtanReduced = q11EdgeS005G010082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P01AtanReduced = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 6474492308075000000000 ≤ (3399212007782178574703 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 6474492308075000000000 ≤ (3399212007782178574703 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (3399212007782178574703 : Int) * 8 < (5 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G010082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G010082P01AtanIndex]
theorem q11EdgeS005G010082P01AtanRatio_exact : (q11EdgeS005G010082P01AtanReduced - (q11EdgeS005G010082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P01AtanReduced * ((q11EdgeS005G010082P01AtanIndex : Rat) / 4)) = q11EdgeS005G010082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P01AtanReduced = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G010082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G010082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G010082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3399212007782178574703 : Int) * 2 - (1 : Int) * 6474492308075000000000) * (6474492308075000000000 : Int) = (161965853744678574703 : Int) * 6474492308075000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P01AtanReduced - ((q11EdgeS005G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (161965853744678574703) (6474492308075000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3399212007782178574703 : Int) * (1 : Int) * (12948984616150000000000 : Int) = (3399212007782178574703 : Int) * 6474492308075000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P01AtanReduced * ((q11EdgeS005G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3399212007782178574703) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 12948984616150000000000 + (3399212007782178574703 : Int) * 1) * (12948984616150000000000 : Int) = (16348196623932178574703 : Int) * 1 * 12948984616150000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P01AtanReduced * ((q11EdgeS005G010082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16348196623932178574703) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16348196623932178574703 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16348196623932178574703 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (161965853744678574703 : Int) * 12948984616150000000000 * (16348196623932178574703 : Int) = (323931707489357149406 : Int) * 6474492308075000000000 * (16348196623932178574703 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P01AtanReduced - ((q11EdgeS005G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P01AtanReduced * ((q11EdgeS005G010082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (323931707489357149406) (16348196623932178574703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P01AtanRatio = N3.frac (323931707489357149406) (16348196623932178574703) := by simp only [q11EdgeS005G010082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (16348196623932178574703 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (16348196623932178574703 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (323931707489357149406 : Int) * 16348196623932178574703 = (323931707489357149406 : Int) * 16348196623932178574703 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P01AtanReduced - ((q11EdgeS005G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P01AtanReduced * ((q11EdgeS005G010082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P01AtanDown_exact : rdn q11EdgeS005G010082P01AtanRatio = q11EdgeS005G010082P01AtanDown := by
  have hBridge1 : q11EdgeS005G010082P01AtanRatio = N3.frac (323931707489357149406) (16348196623932178574703) := by simp only [q11EdgeS005G010082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16348196623932178574703 : Nat) := by decide +kernel
  have hInt3 : (21786297729 : Int) * 16348196623932178574703 ≤ (323931707489357149406 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (323931707489357149406 : Int) * 1099511627776 < ((21786297729 : Int)+1) * 16348196623932178574703 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P01AtanRatio) = N3.frac (21786297729) 1099511627776 := root129_rdn_cert (21786297729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21786297729 : Int) * 1099511627776 = (21786297729 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P01AtanRatio) = q11EdgeS005G010082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P01AtanUp_exact : rup q11EdgeS005G010082P01AtanRatio = q11EdgeS005G010082P01AtanUp := by
  have hBridge1 : q11EdgeS005G010082P01AtanRatio = N3.frac (323931707489357149406) (16348196623932178574703) := by simp only [q11EdgeS005G010082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16348196623932178574703 : Nat) := by decide +kernel
  have hInt3 : ((21786297730 : Int)-1) * 16348196623932178574703 < (323931707489357149406 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (323931707489357149406 : Int) * 1099511627776 ≤ (21786297730 : Int) * 16348196623932178574703 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P01AtanRatio) = N3.frac (21786297730) 1099511627776 := root129_rup_cert (21786297730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P01AtanUp = N3.frac (10893148865) (549755813888) := by simp only [q11EdgeS005G010082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21786297730 : Int) * 549755813888 = (10893148865 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P01AtanRatio) = q11EdgeS005G010082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P01AtanH0 : Rat := ((142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G010082P01AtanH1 : Rat := ((117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G010082P01AtanH2 : Rat := ((19429868945682998892313709826695461880059257810357790275080679790428265211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G010082P01AtanH3 : Rat := ((16071610342288807523078090943878751052892012354055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G010082P01AtanH4 : Rat := ((13293912230842291246750967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G010082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P01AtanP1 : Rat := ((474642768736630557441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G010082P01AtanP2 : Rat := ((225285757913974558096983051531838400468481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G010082P01AtanP3 : Rat := ((106930255893219163572418104083030683917279668492034954580517121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G010082P01AtanP4 : Rat := ((50753672718873950234588105209615894626433955725875052528434317643934371160274447361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G010082P01AtanP5 : Rat := ((24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G010082P01AtanP6 : Rat := ((11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G010082P01AtanH6_exact : hsum (-q11EdgeS005G010082P01AtanDown ^ 2) 6 0 = q11EdgeS005G010082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge8 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (-474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P01AtanH5_exact : hsum (-q11EdgeS005G010082P01AtanDown ^ 2) 5 1 = q11EdgeS005G010082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge8 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (-474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-474642768736630557441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH6)) = q11EdgeS005G010082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P01AtanDown ^ 2) 5 0 q11EdgeS005G010082P01AtanH6 q11EdgeS005G010082P01AtanH5 q11EdgeS005G010082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a55653fd63828d5d : q11EdgeS005G010082P01AtanH4 = N3.frac (13293912230842291246750967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanH4_exact : hsum (-q11EdgeS005G010082P01AtanDown ^ 2) 4 2 = q11EdgeS005G010082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge8 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (-474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P01AtanH4 = N3.frac (13293912230842291246750967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a55653fd63828d5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-474642768736630557441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-474642768736630557441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH5) = N3.frac (-474642768736630557441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-474642768736630557441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293912230842291246750967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH5)) = N3.frac (13293912230842291246750967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293912230842291246750967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293912230842291246750967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH5)) = q11EdgeS005G010082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P01AtanDown ^ 2) 4 1 q11EdgeS005G010082P01AtanH5 q11EdgeS005G010082P01AtanH4 q11EdgeS005G010082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95b4276de9d37b90 : q11EdgeS005G010082P01AtanH3 = N3.frac (16071610342288807523078090943878751052892012354055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanH3_exact : hsum (-q11EdgeS005G010082P01AtanDown ^ 2) 3 3 = q11EdgeS005G010082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge8 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (-474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P01AtanH3 = N3.frac (16071610342288807523078090943878751052892012354055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95b4276de9d37b90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P01AtanH4 = N3.frac (13293912230842291246750967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a55653fd63828d5d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-474642768736630557441 : Int) * (13293912230842291246750967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-701095478732082451777459428623166189035088383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH4) = N3.frac (-701095478732082451777459428623166189035088383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-701095478732082451777459428623166189035088383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071610342288807523078090943878751052892012354055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH4)) = N3.frac (16071610342288807523078090943878751052892012354055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071610342288807523078090943878751052892012354055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071610342288807523078090943878751052892012354055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH4)) = q11EdgeS005G010082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P01AtanDown ^ 2) 3 2 q11EdgeS005G010082P01AtanH4 q11EdgeS005G010082P01AtanH3 q11EdgeS005G010082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_562833af91f31f86 : q11EdgeS005G010082P01AtanH2 = N3.frac (19429868945682998892313709826695461880059257810357790275080679790428265211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanH2_exact : hsum (-q11EdgeS005G010082P01AtanDown ^ 2) 2 4 = q11EdgeS005G010082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge8 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (-474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P01AtanH2 = N3.frac (19429868945682998892313709826695461880059257810357790275080679790428265211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_562833af91f31f86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P01AtanH3 = N3.frac (16071610342288807523078090943878751052892012354055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95b4276de9d37b90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-474642768736630557441 : Int) * (16071610342288807523078090943878751052892012354055 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-1089753375845746620512536295328358808613011054803652851397684758110465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH3) = N3.frac (-1089753375845746620512536295328358808613011054803652851397684758110465) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-1089753375845746620512536295328358808613011054803652851397684758110465 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19429868945682998892313709826695461880059257810357790275080679790428265211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH3)) = N3.frac (19429868945682998892313709826695461880059257810357790275080679790428265211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19429868945682998892313709826695461880059257810357790275080679790428265211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19429868945682998892313709826695461880059257810357790275080679790428265211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH3)) = q11EdgeS005G010082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P01AtanDown ^ 2) 2 3 q11EdgeS005G010082P01AtanH3 q11EdgeS005G010082P01AtanH2 q11EdgeS005G010082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_be6f306658240b7f : q11EdgeS005G010082P01AtanH1 = N3.frac (117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanH1_exact : hsum (-q11EdgeS005G010082P01AtanDown ^ 2) 1 5 = q11EdgeS005G010082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge8 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (-474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P01AtanH1 = N3.frac (117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be6f306658240b7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P01AtanH2 = N3.frac (19429868945682998892313709826695461880059257810357790275080679790428265211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_562833af91f31f86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-474642768736630557441 : Int) * (19429868945682998892313709826695461880059257810357790275080679790428265211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-9222246792568855437252755581013167919675207718786857609484367393040181590459540106501517485051 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH2) = N3.frac (-9222246792568855437252755581013167919675207718786857609484367393040181590459540106501517485051) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-9222246792568855437252755581013167919675207718786857609484367393040181590459540106501517485051 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH2)) = N3.frac (117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH2)) = q11EdgeS005G010082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P01AtanDown ^ 2) 1 4 q11EdgeS005G010082P01AtanH2 q11EdgeS005G010082P01AtanH1 q11EdgeS005G010082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3bb10a79057d785a : q11EdgeS005G010082P01AtanH0 = N3.frac (142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanH0_exact : hsum (-q11EdgeS005G010082P01AtanDown ^ 2) 0 6 = q11EdgeS005G010082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge8 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (-474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P01AtanH0 = N3.frac (142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3bb10a79057d785a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P01AtanH1 = N3.frac (117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be6f306658240b7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-474642768736630557441 : Int) * (117451620235272347965414435572582326799389723106459541774258835328042964373163851630943410229056527 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-18582520740357643652806927073181432788120872764034266899421258397881404228439862800484695283403788428500728993169822469 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH1) = N3.frac (-18582520740357643652806927073181432788120872764034266899421258397881404228439862800484695283403788428500728993169822469) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-18582520740357643652806927073181432788120872764034266899421258397881404228439862800484695283403788428500728993169822469 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH1)) = N3.frac (142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P01AtanDown ^ 2)) * q11EdgeS005G010082P01AtanH1)) = q11EdgeS005G010082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P01AtanDown ^ 2) 0 5 q11EdgeS005G010082P01AtanH1 q11EdgeS005G010082P01AtanH0 q11EdgeS005G010082P01AtanH1_exact hBridge33
theorem q11EdgeS005G010082P01AtanP0_exact : (q11EdgeS005G010082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c704c4e6645098f9 : q11EdgeS005G010082P01AtanP1 = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanP1_exact : (q11EdgeS005G010082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P01AtanP1 = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c704c4e6645098f9
  have hBridge2 : q11EdgeS005G010082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge10 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (474642768736630557441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P01AtanP0 * (q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474642768736630557441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (474642768736630557441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P01AtanP0 * (q11EdgeS005G010082P01AtanDown ^ 2)) = q11EdgeS005G010082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01AtanDown ^ 2) 0 q11EdgeS005G010082P01AtanP0 q11EdgeS005G010082P01AtanP1 q11EdgeS005G010082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d8390f6d510e2ff : q11EdgeS005G010082P01AtanP2 = N3.frac (225285757913974558096983051531838400468481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanP2_exact : (q11EdgeS005G010082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P01AtanP2 = N3.frac (225285757913974558096983051531838400468481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d8390f6d510e2ff
  have hBridge2 : q11EdgeS005G010082P01AtanP1 = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c704c4e6645098f9
  have hBridge3 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge10 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (474642768736630557441 : Int) * (474642768736630557441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (225285757913974558096983051531838400468481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P01AtanP1 * (q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (225285757913974558096983051531838400468481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225285757913974558096983051531838400468481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (225285757913974558096983051531838400468481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P01AtanP1 * (q11EdgeS005G010082P01AtanDown ^ 2)) = q11EdgeS005G010082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01AtanDown ^ 2) 1 q11EdgeS005G010082P01AtanP1 q11EdgeS005G010082P01AtanP2 q11EdgeS005G010082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22c06ffb545717fc : q11EdgeS005G010082P01AtanP3 = N3.frac (106930255893219163572418104083030683917279668492034954580517121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanP3_exact : (q11EdgeS005G010082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P01AtanP3 = N3.frac (106930255893219163572418104083030683917279668492034954580517121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_22c06ffb545717fc
  have hBridge2 : q11EdgeS005G010082P01AtanP2 = N3.frac (225285757913974558096983051531838400468481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d8390f6d510e2ff
  have hBridge3 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge10 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225285757913974558096983051531838400468481 : Int) * (474642768736630557441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (106930255893219163572418104083030683917279668492034954580517121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P01AtanP2 * (q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (106930255893219163572418104083030683917279668492034954580517121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106930255893219163572418104083030683917279668492034954580517121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (106930255893219163572418104083030683917279668492034954580517121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P01AtanP2 * (q11EdgeS005G010082P01AtanDown ^ 2)) = q11EdgeS005G010082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01AtanDown ^ 2) 2 q11EdgeS005G010082P01AtanP2 q11EdgeS005G010082P01AtanP3 q11EdgeS005G010082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4876b4d61a2da2b9 : q11EdgeS005G010082P01AtanP4 = N3.frac (50753672718873950234588105209615894626433955725875052528434317643934371160274447361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanP4_exact : (q11EdgeS005G010082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P01AtanP4 = N3.frac (50753672718873950234588105209615894626433955725875052528434317643934371160274447361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4876b4d61a2da2b9
  have hBridge2 : q11EdgeS005G010082P01AtanP3 = N3.frac (106930255893219163572418104083030683917279668492034954580517121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_22c06ffb545717fc
  have hBridge3 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge10 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106930255893219163572418104083030683917279668492034954580517121 : Int) * (474642768736630557441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (50753672718873950234588105209615894626433955725875052528434317643934371160274447361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P01AtanP3 * (q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (50753672718873950234588105209615894626433955725875052528434317643934371160274447361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50753672718873950234588105209615894626433955725875052528434317643934371160274447361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (50753672718873950234588105209615894626433955725875052528434317643934371160274447361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P01AtanP3 * (q11EdgeS005G010082P01AtanDown ^ 2)) = q11EdgeS005G010082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01AtanDown ^ 2) 3 q11EdgeS005G010082P01AtanP3 q11EdgeS005G010082P01AtanP4 q11EdgeS005G010082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cef223d5a509e827 : q11EdgeS005G010082P01AtanP5 = N3.frac (24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanP5_exact : (q11EdgeS005G010082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P01AtanP5 = N3.frac (24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cef223d5a509e827
  have hBridge2 : q11EdgeS005G010082P01AtanP4 = N3.frac (50753672718873950234588105209615894626433955725875052528434317643934371160274447361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4876b4d61a2da2b9
  have hBridge3 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge10 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50753672718873950234588105209615894626433955725875052528434317643934371160274447361 : Int) * (474642768736630557441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P01AtanP4 * (q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P01AtanP4 * (q11EdgeS005G010082P01AtanDown ^ 2)) = q11EdgeS005G010082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01AtanDown ^ 2) 4 q11EdgeS005G010082P01AtanP4 q11EdgeS005G010082P01AtanP5 q11EdgeS005G010082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ff8d46bd329aece : q11EdgeS005G010082P01AtanP6 = N3.frac (11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanP6_exact : (q11EdgeS005G010082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P01AtanP6 = N3.frac (11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ff8d46bd329aece
  have hBridge2 : q11EdgeS005G010082P01AtanP5 = N3.frac (24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cef223d5a509e827
  have hBridge3 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21786297729 : Int) * (21786297729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474642768736630557441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P01AtanDown ^ 2) = (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanDown) := pow_two q11EdgeS005G010082P01AtanDown
  have hBridge10 : (q11EdgeS005G010082P01AtanDown ^ 2) = N3.frac (474642768736630557441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24089863742839123809521339639685637101874251327082745414563516964243976246857872915308095362081641363201 : Int) * (474642768736630557441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P01AtanP5 * (q11EdgeS005G010082P01AtanDown ^ 2)) = N3.frac (11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P01AtanP5 * (q11EdgeS005G010082P01AtanDown ^ 2)) = q11EdgeS005G010082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P01AtanDown ^ 2) 5 q11EdgeS005G010082P01AtanP5 q11EdgeS005G010082P01AtanP6 q11EdgeS005G010082P01AtanP5_exact hBridge19
def q11EdgeS005G010082P01AtanSeries : QI := ⟨((48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977 : Rat) / (715 * 2 ^ 520)), ((48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G010082P01AtanShifted : QI := ⟨((113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Rat) / (68187713623046875 * 2 ^ 520)), ((22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS005G010082P01AtanPositive : QI := ⟨((113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Rat) / (68187713623046875 * 2 ^ 520)), ((22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS005G010082P01AtanValue : QI := ⟨((132892346119 : Rat) / 274877906944), ((265784692239 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_903ad374ad2941fa : q11EdgeS005G010082P01AtanSeries.lo = N3.frac (48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d98b62b27aafa1a : q11EdgeS005G010082P01AtanSeries.hi = N3.frac (48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanSeries_exact : atser q11EdgeS005G010082P01AtanRatio = q11EdgeS005G010082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P01AtanRatio q11EdgeS005G010082P01AtanDown q11EdgeS005G010082P01AtanUp q11EdgeS005G010082P01AtanH0 q11EdgeS005G010082P01AtanP6 q11EdgeS005G010082P01AtanSeries
    q11EdgeS005G010082P01AtanDown_exact q11EdgeS005G010082P01AtanUp_exact q11EdgeS005G010082P01AtanH0_exact q11EdgeS005G010082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P01AtanDown = N3.frac (21786297729) (1099511627776) := by simp only [q11EdgeS005G010082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P01AtanUp = N3.frac (10893148865) (549755813888) := by simp only [q11EdgeS005G010082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P01AtanH0 = N3.frac (142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3bb10a79057d785a
  have hBridge7 : q11EdgeS005G010082P01AtanP6 = N3.frac (11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ff8d46bd329aece
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21786297729 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (21786297729 : Int) * (142005160774039614787422747533092471655345697732843258938786843351337737806697825841830009735124176940546173729507942313211 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (3093766711677739141799263022343152867571854845226963540931050755320328106290058284127098654296383747612815272742818343905771815997819 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanH0) = N3.frac (3093766711677739141799263022343152867571854845226963540931050755320328106290058284127098654296383747612815272742818343905771815997819) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21786297729 : Int) * (11434079625389331661211231845440233366043813582169089109561231978786328054207372390963341905769330567443202191894995774128641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (249106262975824767111474057743607035187870361559709780961632500445874755063627066016301955883912898539338117249769768640363408372156289 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanP6) = N3.frac (249106262975824767111474057743607035187870361559709780961632500445874755063627066016301955883912898539338117249769768640363408372156289) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (249106262975824767111474057743607035187870361559709780961632500445874755063627066016301955883912898539338117249769768640363408372156289 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (249106262975824767111474057743607035187870361559709780961632500445874755063627066016301955883912898539338117249769768640363408372156289 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanP6) / (13 : Rat)) = N3.frac (249106262975824767111474057743607035187870361559709780961632500445874755063627066016301955883912898539338117249769768640363408372156289) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3093766711677739141799263022343152867571854845226963540931050755320328106290058284127098654296383747612815272742818343905771815997819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (249106262975824767111474057743607035187870361559709780961632500445874755063627066016301955883912898539338117249769768640363408372156289 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanH0) - ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanP6) / (13 : Rat))) = N3.frac (48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3093766711677739141799263022343152867571854845226963540931050755320328106290058284127098654296383747612815272742818343905771815997819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (249106262975824767111474057743607035187870361559709780961632500445874755063627066016301955883912898539338117249769768640363408372156289 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (48621747948949070178413180157802375573920447577701570233319262051022656048420206580946359569977190194165019460648774524799776351205089990556996331633032387767 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanH0) + ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanP6) / (13 : Rat))) = N3.frac (48621747948949070178413180157802375573920447577701570233319262051022656048420206580946359569977190194165019460648774524799776351205089990556996331633032387767) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((10893148865 : Int) * 1099511627776 - (21786297729 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082P01AtanUp - q11EdgeS005G010082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((48621747948949070178413180157802375573920447577701570233319262051022656048420206580946359569977190194165019460648774524799776351205089990556996331633032387767 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanH0) + ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P01AtanUp - q11EdgeS005G010082P01AtanDown)) = N3.frac (48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082P01AtanSeries.lo = N3.frac (48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_903ad374ad2941fa
  have hBridge52 : q11EdgeS005G010082P01AtanSeries.hi = N3.frac (48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d98b62b27aafa1a
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanH0) - ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanP6) / (13 : Rat))) = q11EdgeS005G010082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanH0) + ((q11EdgeS005G010082P01AtanDown * q11EdgeS005G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P01AtanUp - q11EdgeS005G010082P01AtanDown)) = q11EdgeS005G010082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cf4aeb713367e4ae : q11EdgeS005G010082P01AtanShifted.lo = N3.frac (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55e3b6cde88d0613 : q11EdgeS005G010082P01AtanShifted.hi = N3.frac (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanShifted_exact : atanS q11EdgeS005G010082P01AtanReduced = q11EdgeS005G010082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P01AtanReduced q11EdgeS005G010082P01AtanRatio q11EdgeS005G010082P01AtanIndex q11EdgeS005G010082P01AtanSeries q11EdgeS005G010082P01AtanShifted
    q11EdgeS005G010082P01AtanIndex_exact q11EdgeS005G010082P01AtanRatio_exact q11EdgeS005G010082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P01AtanSeries.lo = N3.frac (48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_903ad374ad2941fa
  have hBridge9 : q11EdgeS005G010082P01AtanSeries.hi = N3.frac (48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d98b62b27aafa1a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (48621747948949070178385778468875034849538185431349773459448596311251087972514427005897313346920191216903226245501544105960449158307615316006556356712095195977 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G010082P01AtanSeries.lo) = N3.frac (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (48621747951181120391889114603240217593222561486311817905324716423886953274552347374202491988363209057855416220028050780551582086575335293167687455627029863607 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G010082P01AtanSeries.hi) = N3.frac (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082P01AtanShifted.lo = N3.frac (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf4aeb713367e4ae
  have hBridge21 : q11EdgeS005G010082P01AtanShifted.hi = N3.frac (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55e3b6cde88d0613
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G010082P01AtanSeries.lo) = q11EdgeS005G010082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G010082P01AtanSeries.hi) = q11EdgeS005G010082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2e1c1eb8710f9238 : q11EdgeS005G010082P01AtanPositive.lo = N3.frac (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8b2e50bd6de8e4b : q11EdgeS005G010082P01AtanPositive.hi = N3.frac (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P01AtanPositive_exact : atanP q11EdgeS005G010082P01AtanMagnitude = q11EdgeS005G010082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P01AtanMagnitude q11EdgeS005G010082P01AtanReduced q11EdgeS005G010082P01AtanShifted q11EdgeS005G010082P01AtanPositive
    q11EdgeS005G010082P01AtanReduced_exact q11EdgeS005G010082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P01AtanMagnitude = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3399212007782178574703 : Int) * 1 ≤ (1 : Int) * 6474492308075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P01AtanShifted.lo = N3.frac (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf4aeb713367e4ae
  have hBridge10 : q11EdgeS005G010082P01AtanShifted.hi = N3.frac (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55e3b6cde88d0613
  have hBridge11 : q11EdgeS005G010082P01AtanPositive.lo = N3.frac (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e1c1eb8710f9238
  have hBridge12 : q11EdgeS005G010082P01AtanPositive.hi = N3.frac (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8b2e50bd6de8e4b
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P01AtanShifted.lo = q11EdgeS005G010082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt19 : (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P01AtanShifted.hi = q11EdgeS005G010082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P01AtanValue_exact : atanI q11EdgeS005G010082P01AtanArgument = q11EdgeS005G010082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P01AtanArgument q11EdgeS005G010082P01AtanMagnitude q11EdgeS005G010082P01AtanPositive q11EdgeS005G010082P01AtanValue
    q11EdgeS005G010082P01AtanMagnitude_exact q11EdgeS005G010082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P01AtanArgument = N3.frac (3399212007782178574703) (6474492308075000000000) := by simp only [q11EdgeS005G010082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6474492308075000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6474492308075000000000 ≤ (3399212007782178574703 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P01AtanPositive.lo = N3.frac (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e1c1eb8710f9238
  have hBridge10 : q11EdgeS005G010082P01AtanPositive.hi = N3.frac (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8b2e50bd6de8e4b
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (531569384476 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35265214772017395320878685451812005210896845772776611911744699589327309270874527022430407144885301709930979674969919548192037184723071986610332566673013935307812330931224576 rfl
  have hInt13 : (113152461824156111611960060244311554714465265360240956174920601298826739738912479049833031860613010152188356653160299919984035537937352432021926547555152153060545786443351801 : Int) * 1099511627776 < ((531569384476 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 198782213692556748385064377871361334172593060519302520536310633229546257172059703651723404456416845526357418240150625528966996658307733616702657155967370064692187669068775423 rfl
  have hBridge14 : (rdn q11EdgeS005G010082P01AtanPositive.lo) = N3.frac (531569384476) 1099511627776 := root129_rdn_cert (531569384476 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((531569384478 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7053043006445707941123408257912059817566634699188801390657101535757680078586901175132217857052127438339153014086406139679134563982159903850854038144681000730659940688986111 rfl
  have hInt17 : (22630492364873795301669765903573116372671922807587315581165035009529544286167056224375557374806388038883144144163229430522295319402163448743965887544951355138190151229292187 : Int) * 1099511627776 ≤ (531569384478 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39756442686469120800065204406722608059131346559227025098953965028017033209999944959698544463208302008918526568937702875752672204624001216811743906383395799269340059311013888 rfl
  have hBridge18 : (rup q11EdgeS005G010082P01AtanPositive.hi) = N3.frac (531569384478) 1099511627776 := root129_rup_cert (531569384478 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082P01AtanValue.lo = N3.frac (132892346119) (274877906944) := by simp only [q11EdgeS005G010082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082P01AtanValue.hi = N3.frac (265784692239) (549755813888) := by simp only [q11EdgeS005G010082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (531569384476 : Int) * 274877906944 = (132892346119 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082P01AtanPositive.lo) = q11EdgeS005G010082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (531569384478 : Int) * 549755813888 = (265784692239 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082P01AtanPositive.hi) = q11EdgeS005G010082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082P01 : EV := ⟨⟨((55899721681 : Rat) / 549755813888), ((55899721683 : Rat) / 549755813888)⟩, ⟨((137208308817 : Rat) / 549755813888), ((274416617635 : Rat) / 1099511627776)⟩, ⟨((132892346119 : Rat) / 274877906944), ((265784692239 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G010082P01AtU_exact : edge q11EdgeS005G010082P01U q11EdgeS005G010082Y = q11EdgeS005G010082P01 := by
  refine q11Edge082_exact q11EdgeS005G010082P01U q11EdgeS005G010082Y q11EdgeS005G010082P01LogArgument q11EdgeS005G010082P01AtanArgument q11EdgeS005G010082P01LogValue q11EdgeS005G010082P01AtanValue q11EdgeS005G010082P01
    q11EdgeS005G010082P01LogArgument_exact q11EdgeS005G010082P01AtanArgument_exact q11EdgeS005G010082P01LogValue_exact q11EdgeS005G010082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P01U = N3.frac (3399212007782178574703) (5697425727756704922500) := by simp only [q11EdgeS005G010082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 5697425727756704922500 ≤ (3399212007782178574703 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P01LogValue.lo = N3.frac (137208308817) (274877906944) := by simp only [q11EdgeS005G010082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P01LogValue.hi = N3.frac (274416617635) (549755813888) := by simp only [q11EdgeS005G010082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (137208308817 : Int) * (549755813888 : Int) = (137208308817 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.lo) = N3.frac (137208308817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (274416617635 : Int) * (1099511627776 : Int) = (274416617635 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.hi) = N3.frac (274416617635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P01AtanValue.lo = N3.frac (132892346119) (274877906944) := by simp only [q11EdgeS005G010082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P01AtanValue.hi = N3.frac (265784692239) (549755813888) := by simp only [q11EdgeS005G010082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((137208308817 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-412547505071 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.lo) - (1 : Rat)) = N3.frac (-412547505071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (240937916771486002086003343360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3399212007782178574703 : Int) * (-412547505071 : Int) * (240937916771486002086003343360000 : Int) = (-107872033309070954385439495755301 : Int) * 5697425727756704922500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.lo) - (1 : Rat))) = N3.frac (-107872033309070954385439495755301) (240937916771486002086003343360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (376465494955446878259380224 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (132892346119 : Int) * (376465494955446878259380224 : Int) = (206829440564785115050703125 : Int) * 2278970291102681969 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P01AtanValue.lo) = N3.frac (206829440564785115050703125) (376465494955446878259380224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (240937916771486002086003343360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (376465494955446878259380224 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (240937916771486002086003343360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-107872033309070954385439495755301 : Int) * 376465494955446878259380224 + (206829440564785115050703125 : Int) * 240937916771486002086003343360000) * (240937916771486002086003343360000 : Int) = (24498808652391519247010504244699 : Int) * 240937916771486002086003343360000 * 376465494955446878259380224 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P01AtanValue.lo)) = N3.frac (24498808652391519247010504244699) (240937916771486002086003343360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((274416617635 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-825095010141 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.hi) - (1 : Rat)) = N3.frac (-825095010141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5697425727756704922500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3399212007782178574703 : Int) * (-825095010141 : Int) * (6264385836058636054236086927360000 : Int) = (-2804672866032445602013644711063123 : Int) * 5697425727756704922500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.hi) - (1 : Rat))) = N3.frac (-2804672866032445602013644711063123) (6264385836058636054236086927360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (265784692239 : Int) * (9788102868841618834743885824 : Int) = (5377565454704645779781015625 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P01AtanValue.hi) = N3.frac (5377565454704645779781015625) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2804672866032445602013644711063123 : Int) * 9788102868841618834743885824 + (5377565454704645779781015625 : Int) * 6264385836058636054236086927360000) * (6264385836058636054236086927360000 : Int) = (636969024978527697046205288936877 : Int) * 6264385836058636054236086927360000 * 9788102868841618834743885824 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P01AtanValue.hi)) = N3.frac (636969024978527697046205288936877) (6264385836058636054236086927360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (240937916771486002086003343360000 : Nat) := by decide +kernel
  have hInt79 : (111799443362 : Int) * 240937916771486002086003343360000 ≤ (24498808652391519247010504244699 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (24498808652391519247010504244699 : Int) * 1099511627776 < ((111799443362 : Int)+1) * 240937916771486002086003343360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P01AtanValue.lo))) = N3.frac (111799443362) 1099511627776 := root129_rdn_cert (111799443362 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6264385836058636054236086927360000 : Nat) := by decide +kernel
  have hInt83 : ((111799443366 : Int)-1) * 6264385836058636054236086927360000 < (636969024978527697046205288936877 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (636969024978527697046205288936877 : Int) * 1099511627776 ≤ (111799443366 : Int) * 6264385836058636054236086927360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P01AtanValue.hi))) = N3.frac (111799443366) 1099511627776 := root129_rup_cert (111799443366 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P01.g.lo = N3.frac (55899721681) (549755813888) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (111799443362 : Int) * 549755813888 = (55899721681 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P01AtanValue.lo))) = q11EdgeS005G010082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P01.g.hi = N3.frac (55899721683) (549755813888) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (111799443366 : Int) * 549755813888 = (55899721683 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P01AtanValue.hi))) = q11EdgeS005G010082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P01.l.lo = N3.frac (137208308817) (549755813888) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (137208308817 : Int) * 549755813888 = (137208308817 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.lo) = q11EdgeS005G010082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P01.l.hi = N3.frac (274416617635) (1099511627776) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (274416617635 : Int) * 1099511627776 = (274416617635 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P01LogValue.hi) = q11EdgeS005G010082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P01.a.lo = N3.frac (132892346119) (274877906944) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (132892346119 : Int) * 274877906944 = (132892346119 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P01AtanValue.lo = q11EdgeS005G010082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P01.a.hi = N3.frac (265784692239) (549755813888) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (265784692239 : Int) * 549755813888 = (265784692239 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P01AtanValue.hi = q11EdgeS005G010082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P01_exact : edge (q11EdgeS005G010082X - pinnedEdge 1) q11EdgeS005G010082Y = q11EdgeS005G010082P01 := by
  rw [q11EdgeS005G010082P01U_exact]
  exact q11EdgeS005G010082P01AtU_exact

end Li2Lean.P0.Q11Data
end
