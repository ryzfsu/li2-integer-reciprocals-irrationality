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

def q11EdgeS005G010082P03U : Rat := ((987427787921501172039 : Rat) / 2848712863878352461250)
def q11EdgeS005G010082P03LogArgument : Rat := ((11454776298190134273449322755455250675417521 : Rat) / 8115164980826004678992671163683932751562500)
def q11EdgeS005G010082P03AtanArgument : Rat := ((987427787921501172039 : Rat) / 3237246154037500000000)
theorem q11EdgeS005G010082P03U_exact : q11EdgeS005G010082X - pinnedEdge 3 = q11EdgeS005G010082P03U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2848712863878352461250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (20 : Int) * 11394851455513409845000) * (2848712863878352461250 : Int) = (987427787921501172039 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 3) = N3.frac (987427787921501172039) (2848712863878352461250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P03U = N3.frac (987427787921501172039) (2848712863878352461250) := by simp only [q11EdgeS005G010082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2848712863878352461250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2848712863878352461250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (987427787921501172039 : Int) * 2848712863878352461250 = (987427787921501172039 : Int) * 2848712863878352461250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 3) = q11EdgeS005G010082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P03LogArgument_exact : q11EdgeS005G010082P03U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P03LogArgument := by
  have hBridge1 : q11EdgeS005G010082P03U = N3.frac (987427787921501172039) (2848712863878352461250) := by simp only [q11EdgeS005G010082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2848712863878352461250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2848712863878352461250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8115164980826004678992671163683932751562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (987427787921501172039 : Int) * (987427787921501172039 : Int) * (8115164980826004678992671163683932751562500 : Int) = (975013636359549095897916505455250675417521 : Int) * 2848712863878352461250 * 2848712863878352461250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P03U * q11EdgeS005G010082P03U) = N3.frac (975013636359549095897916505455250675417521) (8115164980826004678992671163683932751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03U ^ 2) = (q11EdgeS005G010082P03U * q11EdgeS005G010082P03U) := pow_two q11EdgeS005G010082P03U
  have hBridge8 : (q11EdgeS005G010082P03U ^ 2) = N3.frac (975013636359549095897916505455250675417521) (8115164980826004678992671163683932751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2589796923230000000 : Int) * (2589796923230000000 : Int) * (5193705587728642994555309544757716961 : Int) = (6707048103571574513632900000000000000 : Int) * 2278970291102681969 * 2278970291102681969 := by decide +kernel
  have hBridge14 : (q11EdgeS005G010082Y * q11EdgeS005G010082Y) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G010082Y ^ 2) = (q11EdgeS005G010082Y * q11EdgeS005G010082Y) := pow_two q11EdgeS005G010082Y
  have hBridge16 : (q11EdgeS005G010082Y ^ 2) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := hBridge15.trans hBridge14
  have hInt17 : (8115164980826004678992671163683932751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8115164980826004678992671163683932751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((975013636359549095897916505455250675417521 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 8115164980826004678992671163683932751562500) * (8115164980826004678992671163683932751562500 : Int) = (11454776298190134273449322755455250675417521 : Int) * 8115164980826004678992671163683932751562500 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P03U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (11454776298190134273449322755455250675417521) (8115164980826004678992671163683932751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P03LogArgument = N3.frac (11454776298190134273449322755455250675417521) (8115164980826004678992671163683932751562500) := by simp only [q11EdgeS005G010082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (8115164980826004678992671163683932751562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8115164980826004678992671163683932751562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11454776298190134273449322755455250675417521 : Int) * 8115164980826004678992671163683932751562500 = (11454776298190134273449322755455250675417521 : Int) * 8115164980826004678992671163683932751562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P03U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P03AtanArgument_exact : q11EdgeS005G010082P03U / q11EdgeS005G010082Y = q11EdgeS005G010082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P03U = N3.frac (987427787921501172039) (2848712863878352461250) := by simp only [q11EdgeS005G010082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2848712863878352461250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (987427787921501172039 : Int) * 2278970291102681969 * (3237246154037500000000 : Int) = (987427787921501172039 : Int) * 2848712863878352461250 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P03U / q11EdgeS005G010082Y) = N3.frac (987427787921501172039) (3237246154037500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P03AtanArgument = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (987427787921501172039 : Int) * 3237246154037500000000 = (987427787921501172039 : Int) * 3237246154037500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P03U / q11EdgeS005G010082Y) = q11EdgeS005G010082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P03LogK : Int := 1
def q11EdgeS005G010082P03LogDown : Rat := ((775995297889 : Rat) / 1099511627776)
def q11EdgeS005G010082P03LogUp : Rat := ((387997648945 : Rat) / 549755813888)
def q11EdgeS005G010082P03LogY : Rat := ((-323516329887 : Rat) / 1875506925665)
theorem q11EdgeS005G010082P03LogK_exact : logRed q11EdgeS005G010082P03LogArgument = q11EdgeS005G010082P03LogK := by
  have hBridge1 : q11EdgeS005G010082P03LogArgument = N3.frac (11454776298190134273449322755455250675417521) (8115164980826004678992671163683932751562500) := by simp only [q11EdgeS005G010082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8115164980826004678992671163683932751562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3286562168904305739662881633030021310952619 : Int) * 11454776298190134273449322755455250675417521 + (4639071974980539085657466001260156440255247 : Int) * 8115164980826004678992671163683932751562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P03LogArgument.num = (11454776298190134273449322755455250675417521 : Int) ∧ q11EdgeS005G010082P03LogArgument.den = (8115164980826004678992671163683932751562500 : Nat) := N3.canonical hInt2 (-3286562168904305739662881633030021310952619) (4639071974980539085657466001260156440255247) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 11454776298190134273449322755455250675417521 := by decide +kernel
  have hInt6 : (11454776298190134273449322755455250675417521 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11454776298190134273449322755455250675417521 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8115164980826004678992671163683932751562500 := by decide +kernel
  have hInt9 : (8115164980826004678992671163683932751562500 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 8115164980826004678992671163683932751562500 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (8115164980826004678992671163683932751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16230329961652009357985342327367865503125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11454776298190134273449322755455250675417521 : Int) * 1 * (16230329961652009357985342327367865503125000 : Int) = (11454776298190134273449322755455250675417521 : Int) * 8115164980826004678992671163683932751562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P03LogArgument / pow2z (1 : Int)) = N3.frac (11454776298190134273449322755455250675417521) (16230329961652009357985342327367865503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16230329961652009357985342327367865503125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (11454776298190134273449322755455250675417521 : Int) * 3 ≤ (4 : Int) * 16230329961652009357985342327367865503125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (16230329961652009357985342327367865503125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 16230329961652009357985342327367865503125000 ≤ (11454776298190134273449322755455250675417521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11454776298190134273449322755455250675417521 : Int) - (Nat.log2 8115164980826004678992671163683932751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G010082P03LogDown_exact : rdn (q11EdgeS005G010082P03LogArgument / pow2z q11EdgeS005G010082P03LogK) = q11EdgeS005G010082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogArgument = N3.frac (11454776298190134273449322755455250675417521) (8115164980826004678992671163683932751562500) := by simp only [q11EdgeS005G010082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8115164980826004678992671163683932751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16230329961652009357985342327367865503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11454776298190134273449322755455250675417521 : Int) * 1 * (16230329961652009357985342327367865503125000 : Int) = (11454776298190134273449322755455250675417521 : Int) * 8115164980826004678992671163683932751562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P03LogArgument / pow2z q11EdgeS005G010082P03LogK) = N3.frac (11454776298190134273449322755455250675417521) (16230329961652009357985342327367865503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16230329961652009357985342327367865503125000 : Nat) := by decide +kernel
  have hInt17 : (775995297889 : Int) * 16230329961652009357985342327367865503125000 ≤ (11454776298190134273449322755455250675417521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11454776298190134273449322755455250675417521 : Int) * 1099511627776 < ((775995297889 : Int)+1) * 16230329961652009357985342327367865503125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P03LogArgument / pow2z q11EdgeS005G010082P03LogK)) = N3.frac (775995297889) 1099511627776 := root129_rdn_cert (775995297889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P03LogDown = N3.frac (775995297889) (1099511627776) := by simp only [q11EdgeS005G010082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (775995297889 : Int) * 1099511627776 = (775995297889 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P03LogArgument / pow2z q11EdgeS005G010082P03LogK)) = q11EdgeS005G010082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P03LogUp_exact : rup (q11EdgeS005G010082P03LogArgument / pow2z q11EdgeS005G010082P03LogK) = q11EdgeS005G010082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogArgument = N3.frac (11454776298190134273449322755455250675417521) (8115164980826004678992671163683932751562500) := by simp only [q11EdgeS005G010082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8115164980826004678992671163683932751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16230329961652009357985342327367865503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11454776298190134273449322755455250675417521 : Int) * 1 * (16230329961652009357985342327367865503125000 : Int) = (11454776298190134273449322755455250675417521 : Int) * 8115164980826004678992671163683932751562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P03LogArgument / pow2z q11EdgeS005G010082P03LogK) = N3.frac (11454776298190134273449322755455250675417521) (16230329961652009357985342327367865503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16230329961652009357985342327367865503125000 : Nat) := by decide +kernel
  have hInt17 : ((775995297890 : Int)-1) * 16230329961652009357985342327367865503125000 < (11454776298190134273449322755455250675417521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11454776298190134273449322755455250675417521 : Int) * 1099511627776 ≤ (775995297890 : Int) * 16230329961652009357985342327367865503125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P03LogArgument / pow2z q11EdgeS005G010082P03LogK)) = N3.frac (775995297890) 1099511627776 := root129_rup_cert (775995297890 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P03LogUp = N3.frac (387997648945) (549755813888) := by simp only [q11EdgeS005G010082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (775995297890 : Int) * 549755813888 = (387997648945 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P03LogArgument / pow2z q11EdgeS005G010082P03LogK)) = q11EdgeS005G010082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P03LogY_exact : logCoordinate q11EdgeS005G010082P03LogDown = q11EdgeS005G010082P03LogY := by
  have hBridge1 : q11EdgeS005G010082P03LogDown = N3.frac (775995297889) (1099511627776) := by simp only [q11EdgeS005G010082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775995297889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323516329887 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P03LogDown - (1 : Rat)) = N3.frac (-323516329887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((775995297889 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1875506925665 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P03LogDown + (1 : Rat)) = N3.frac (1875506925665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-323516329887 : Int) * 1099511627776 * (1875506925665 : Int) = (-323516329887 : Int) * 1099511627776 * (1875506925665 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P03LogDown - (1 : Rat)) / (q11EdgeS005G010082P03LogDown + (1 : Rat))) = N3.frac (-323516329887) (1875506925665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P03LogDown = ((q11EdgeS005G010082P03LogDown - (1 : Rat)) / (q11EdgeS005G010082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P03LogDown = N3.frac (-323516329887) (1875506925665) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-323516329887 : Int) * 1875506925665 = (-323516329887 : Int) * 1875506925665 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P03LogDown = q11EdgeS005G010082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P03LogH0 : Rat := ((41883353715318243502996999015090127944315044880407393072938334854724307180674559222903404510233145195026073615703946273107868 : Rat) / 41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125)
def q11EdgeS005G010082P03LogH1 : Rat := ((12003026891982859580256366733464056947885965036635567919129286102314962191454015564180575452169935341 : Rat) / 35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375)
def q11EdgeS005G010082P03LogH2 : Rat := ((684826322212454338061862504534103660635052181425372406333281939623098046688 : Rat) / 3351218604702434476968190882048458514973159658913650162909522998353909578125)
def q11EdgeS005G010082P03LogH3 : Rat := ((139329342268710214010336220479658316181973957132727 : Rat) / 952720288997183362888441281327653762829459259698125)
def q11EdgeS005G010082P03LogH4 : Rat := ((39634753851723166077509396 : Rat) / 348235096593520603733530275)
def q11EdgeS005G010082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P03LogP1 : Rat := ((104662815703554209432769 : Rat) / 3517526228217379835692225)
def q11EdgeS005G010082P03LogP2 : Rat := ((10954304990996153623654839180038584136731007361 : Rat) / 12372990766197186531018717939320178738044925450625)
def q11EdgeS005G010082P03LogP3 : Rat := ((1146508404433154480249900658336508500254347877091830962910473773612609 : Rat) / 43522319541590058142444037429200759934716359206670781336487311666933890625)
def q11EdgeS005G010082P03LogP4 : Rat := ((119996797835763241321809895777009008175839016531561508707117008023309685031402021953836184321 : Rat) / 153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625)
def q11EdgeS005G010082P03LogP5 : Rat := ((12559202736901140746069157948905872931405686375572127493384232732726839064106518473927193897981396429479088741414849 : Rat) / 538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625)
def q11EdgeS005G010082P03LogP6 : Rat := ((1314481521435857719861149053656440890607358305174210757715720242547404239031294369657947530015603687867156249004380692036100384582803786881 : Rat) / 1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625)
theorem q11EdgeS005G010082P03LogH6_exact : hsum (q11EdgeS005G010082P03LogY ^ 2) 6 0 = q11EdgeS005G010082P03LogH6 := by
  have hBridge1 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge8 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P03LogH5_exact : hsum (q11EdgeS005G010082P03LogY ^ 2) 5 1 = q11EdgeS005G010082P03LogH5 := by
  have hBridge1 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge8 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104662815703554209432769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3517526228217379835692225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH6)) = q11EdgeS005G010082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 5 0 q11EdgeS005G010082P03LogH6 q11EdgeS005G010082P03LogH5 q11EdgeS005G010082P03LogH6_exact hBridge32
theorem q11EdgeS005G010082P03LogH4_exact : hsum (q11EdgeS005G010082P03LogY ^ 2) 4 2 = q11EdgeS005G010082P03LogH4 := by
  have hBridge1 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge8 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogH4 = N3.frac (39634753851723166077509396) (348235096593520603733530275) := by simp only [q11EdgeS005G010082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38692788510391178192614475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104662815703554209432769 : Int) * (1 : Int) * (38692788510391178192614475 : Int) = (104662815703554209432769 : Int) * 3517526228217379835692225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH5) = N3.frac (104662815703554209432769) (38692788510391178192614475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38692788510391178192614475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (348235096593520603733530275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38692788510391178192614475 + (104662815703554209432769 : Int) * 9) * (348235096593520603733530275 : Int) = (39634753851723166077509396 : Int) * 9 * 38692788510391178192614475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH5)) = N3.frac (39634753851723166077509396) (348235096593520603733530275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348235096593520603733530275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (348235096593520603733530275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39634753851723166077509396 : Int) * 348235096593520603733530275 = (39634753851723166077509396 : Int) * 348235096593520603733530275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH5)) = q11EdgeS005G010082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 4 1 q11EdgeS005G010082P03LogH5 q11EdgeS005G010082P03LogH4 q11EdgeS005G010082P03LogH5_exact hBridge32
theorem q11EdgeS005G010082P03LogH3_exact : hsum (q11EdgeS005G010082P03LogY ^ 2) 3 3 = q11EdgeS005G010082P03LogH3 := by
  have hBridge1 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge8 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogH3 = N3.frac (139329342268710214010336220479658316181973957132727) (952720288997183362888441281327653762829459259698125) := by simp only [q11EdgeS005G010082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P03LogH4 = N3.frac (39634753851723166077509396) (348235096593520603733530275) := by simp only [q11EdgeS005G010082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (348235096593520603733530275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (136102898428169051841205897332521966118494179956875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104662815703554209432769 : Int) * (39634753851723166077509396 : Int) * (136102898428169051841205897332521966118494179956875 : Int) = (460920548648737452732903306733764294782825310836 : Int) * 3517526228217379835692225 * 348235096593520603733530275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH4) = N3.frac (460920548648737452732903306733764294782825310836) (136102898428169051841205897332521966118494179956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136102898428169051841205897332521966118494179956875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (952720288997183362888441281327653762829459259698125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 136102898428169051841205897332521966118494179956875 + (460920548648737452732903306733764294782825310836 : Int) * 7) * (952720288997183362888441281327653762829459259698125 : Int) = (139329342268710214010336220479658316181973957132727 : Int) * 7 * 136102898428169051841205897332521966118494179956875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH4)) = N3.frac (139329342268710214010336220479658316181973957132727) (952720288997183362888441281327653762829459259698125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (952720288997183362888441281327653762829459259698125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (952720288997183362888441281327653762829459259698125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (139329342268710214010336220479658316181973957132727 : Int) * 952720288997183362888441281327653762829459259698125 = (139329342268710214010336220479658316181973957132727 : Int) * 952720288997183362888441281327653762829459259698125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH4)) = q11EdgeS005G010082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 3 2 q11EdgeS005G010082P03LogH4 q11EdgeS005G010082P03LogH3 q11EdgeS005G010082P03LogH4_exact hBridge32
theorem q11EdgeS005G010082P03LogH2_exact : hsum (q11EdgeS005G010082P03LogY ^ 2) 2 4 = q11EdgeS005G010082P03LogH2 := by
  have hBridge1 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge8 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogH2 = N3.frac (684826322212454338061862504534103660635052181425372406333281939623098046688) (3351218604702434476968190882048458514973159658913650162909522998353909578125) := by simp only [q11EdgeS005G010082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P03LogH3 = N3.frac (139329342268710214010336220479658316181973957132727) (952720288997183362888441281327653762829459259698125) := by simp only [q11EdgeS005G010082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (952720288997183362888441281327653762829459259698125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3351218604702434476968190882048458514973159658913650162909522998353909578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104662815703554209432769 : Int) * (139329342268710214010336220479658316181973957132727 : Int) * (3351218604702434476968190882048458514973159658913650162909522998353909578125 : Int) = (14582601271967442668224328124411957640420249642642373751377339952316131063 : Int) * 3517526228217379835692225 * 952720288997183362888441281327653762829459259698125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH3) = N3.frac (14582601271967442668224328124411957640420249642642373751377339952316131063) (3351218604702434476968190882048458514973159658913650162909522998353909578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3351218604702434476968190882048458514973159658913650162909522998353909578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3351218604702434476968190882048458514973159658913650162909522998353909578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3351218604702434476968190882048458514973159658913650162909522998353909578125 + (14582601271967442668224328124411957640420249642642373751377339952316131063 : Int) * 5) * (3351218604702434476968190882048458514973159658913650162909522998353909578125 : Int) = (684826322212454338061862504534103660635052181425372406333281939623098046688 : Int) * 5 * 3351218604702434476968190882048458514973159658913650162909522998353909578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH3)) = N3.frac (684826322212454338061862504534103660635052181425372406333281939623098046688) (3351218604702434476968190882048458514973159658913650162909522998353909578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3351218604702434476968190882048458514973159658913650162909522998353909578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3351218604702434476968190882048458514973159658913650162909522998353909578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (684826322212454338061862504534103660635052181425372406333281939623098046688 : Int) * 3351218604702434476968190882048458514973159658913650162909522998353909578125 = (684826322212454338061862504534103660635052181425372406333281939623098046688 : Int) * 3351218604702434476968190882048458514973159658913650162909522998353909578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH3)) = q11EdgeS005G010082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 2 3 q11EdgeS005G010082P03LogH3 q11EdgeS005G010082P03LogH2 q11EdgeS005G010082P03LogH3_exact hBridge32
theorem q11EdgeS005G010082P03LogH1_exact : hsum (q11EdgeS005G010082P03LogY ^ 2) 1 5 = q11EdgeS005G010082P03LogH1 := by
  have hBridge1 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge8 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogH1 = N3.frac (12003026891982859580256366733464056947885965036635567919129286102314962191454015564180575452169935341) (35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375) := by simp only [q11EdgeS005G010082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P03LogH2 = N3.frac (684826322212454338061862504534103660635052181425372406333281939623098046688) (3351218604702434476968190882048458514973159658913650162909522998353909578125) := by simp only [q11EdgeS005G010082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3351218604702434476968190882048458514973159658913650162909522998353909578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11787999338530864757846016078657706533395524123575503106861320934231574480726025255733267167092578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104662815703554209432769 : Int) * (684826322212454338061862504534103660635052181425372406333281939623098046688 : Int) * (11787999338530864757846016078657706533395524123575503106861320934231574480726025255733267167092578125 : Int) = (71675851150664940803450218268783471496813637686688270755988389361129236909330102815769428359119072 : Int) * 3517526228217379835692225 * 3351218604702434476968190882048458514973159658913650162909522998353909578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH2) = N3.frac (71675851150664940803450218268783471496813637686688270755988389361129236909330102815769428359119072) (11787999338530864757846016078657706533395524123575503106861320934231574480726025255733267167092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11787999338530864757846016078657706533395524123575503106861320934231574480726025255733267167092578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11787999338530864757846016078657706533395524123575503106861320934231574480726025255733267167092578125 + (71675851150664940803450218268783471496813637686688270755988389361129236909330102815769428359119072 : Int) * 3) * (35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375 : Int) = (12003026891982859580256366733464056947885965036635567919129286102314962191454015564180575452169935341 : Int) * 3 * 11787999338530864757846016078657706533395524123575503106861320934231574480726025255733267167092578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH2)) = N3.frac (12003026891982859580256366733464056947885965036635567919129286102314962191454015564180575452169935341) (35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12003026891982859580256366733464056947885965036635567919129286102314962191454015564180575452169935341 : Int) * 35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375 = (12003026891982859580256366733464056947885965036635567919129286102314962191454015564180575452169935341 : Int) * 35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH2)) = q11EdgeS005G010082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 1 4 q11EdgeS005G010082P03LogH2 q11EdgeS005G010082P03LogH1 q11EdgeS005G010082P03LogH2_exact hBridge32
theorem q11EdgeS005G010082P03LogH0_exact : hsum (q11EdgeS005G010082P03LogY ^ 2) 0 6 = q11EdgeS005G010082P03LogH0 := by
  have hBridge1 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge8 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P03LogH0 = N3.frac (41883353715318243502996999015090127944315044880407393072938334854724307180674559222903404510233145195026073615703946273107868) (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125) := by simp only [q11EdgeS005G010082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P03LogH1 = N3.frac (12003026891982859580256366733464056947885965036635567919129286102314962191454015564180575452169935341) (35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375) := by simp only [q11EdgeS005G010082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104662815703554209432769 : Int) * (12003026891982859580256366733464056947885965036635567919129286102314962191454015564180575452169935341 : Int) * (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 : Int) = (418756863826802370402872307519524391183413130167075827457072547985726968272901507562344182636039882756048188426177005529743 : Int) * 3517526228217379835692225 * 35363998015592594273538048235973119600186572370726509320583962802694723442178075767199801501277734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH1) = N3.frac (418756863826802370402872307519524391183413130167075827457072547985726968272901507562344182636039882756048188426177005529743) (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 + (418756863826802370402872307519524391183413130167075827457072547985726968272901507562344182636039882756048188426177005529743 : Int) * 1) * (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 : Int) = (41883353715318243502996999015090127944315044880407393072938334854724307180674559222903404510233145195026073615703946273107868 : Int) * 1 * 41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH1)) = N3.frac (41883353715318243502996999015090127944315044880407393072938334854724307180674559222903404510233145195026073615703946273107868) (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41883353715318243502996999015090127944315044880407393072938334854724307180674559222903404510233145195026073615703946273107868 : Int) * 41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 = (41883353715318243502996999015090127944315044880407393072938334854724307180674559222903404510233145195026073615703946273107868 : Int) * 41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P03LogY ^ 2) * q11EdgeS005G010082P03LogH1)) = q11EdgeS005G010082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 0 5 q11EdgeS005G010082P03LogH1 q11EdgeS005G010082P03LogH0 q11EdgeS005G010082P03LogH1_exact hBridge32
theorem q11EdgeS005G010082P03LogP0_exact : (q11EdgeS005G010082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P03LogP0 := by
  have hBridge1 : q11EdgeS005G010082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P03LogP1_exact : (q11EdgeS005G010082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P03LogP1 := by
  have hBridge1 : q11EdgeS005G010082P03LogP1 = N3.frac (104662815703554209432769) (3517526228217379835692225) := by simp only [q11EdgeS005G010082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge10 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (104662815703554209432769 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1 * 3517526228217379835692225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P03LogP0 * (q11EdgeS005G010082P03LogY ^ 2)) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (104662815703554209432769 : Int) * 3517526228217379835692225 = (104662815703554209432769 : Int) * 3517526228217379835692225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P03LogP0 * (q11EdgeS005G010082P03LogY ^ 2)) = q11EdgeS005G010082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 0 q11EdgeS005G010082P03LogP0 q11EdgeS005G010082P03LogP1 q11EdgeS005G010082P03LogP0_exact hBridge19
theorem q11EdgeS005G010082P03LogP2_exact : (q11EdgeS005G010082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P03LogP2 := by
  have hBridge1 : q11EdgeS005G010082P03LogP2 = N3.frac (10954304990996153623654839180038584136731007361) (12372990766197186531018717939320178738044925450625) := by simp only [q11EdgeS005G010082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P03LogP1 = N3.frac (104662815703554209432769) (3517526228217379835692225) := by simp only [q11EdgeS005G010082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge10 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge9.trans hBridge8
  have hInt11 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12372990766197186531018717939320178738044925450625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (104662815703554209432769 : Int) * (104662815703554209432769 : Int) * (12372990766197186531018717939320178738044925450625 : Int) = (10954304990996153623654839180038584136731007361 : Int) * 3517526228217379835692225 * 3517526228217379835692225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P03LogP1 * (q11EdgeS005G010082P03LogY ^ 2)) = N3.frac (10954304990996153623654839180038584136731007361) (12372990766197186531018717939320178738044925450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12372990766197186531018717939320178738044925450625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12372990766197186531018717939320178738044925450625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10954304990996153623654839180038584136731007361 : Int) * 12372990766197186531018717939320178738044925450625 = (10954304990996153623654839180038584136731007361 : Int) * 12372990766197186531018717939320178738044925450625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P03LogP1 * (q11EdgeS005G010082P03LogY ^ 2)) = q11EdgeS005G010082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 1 q11EdgeS005G010082P03LogP1 q11EdgeS005G010082P03LogP2 q11EdgeS005G010082P03LogP1_exact hBridge19
theorem q11EdgeS005G010082P03LogP3_exact : (q11EdgeS005G010082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P03LogP3 := by
  have hBridge1 : q11EdgeS005G010082P03LogP3 = N3.frac (1146508404433154480249900658336508500254347877091830962910473773612609) (43522319541590058142444037429200759934716359206670781336487311666933890625) := by simp only [q11EdgeS005G010082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P03LogP2 = N3.frac (10954304990996153623654839180038584136731007361) (12372990766197186531018717939320178738044925450625) := by simp only [q11EdgeS005G010082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge10 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge9.trans hBridge8
  have hInt11 : (12372990766197186531018717939320178738044925450625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (43522319541590058142444037429200759934716359206670781336487311666933890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10954304990996153623654839180038584136731007361 : Int) * (104662815703554209432769 : Int) * (43522319541590058142444037429200759934716359206670781336487311666933890625 : Int) = (1146508404433154480249900658336508500254347877091830962910473773612609 : Int) * 12372990766197186531018717939320178738044925450625 * 3517526228217379835692225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P03LogP2 * (q11EdgeS005G010082P03LogY ^ 2)) = N3.frac (1146508404433154480249900658336508500254347877091830962910473773612609) (43522319541590058142444037429200759934716359206670781336487311666933890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43522319541590058142444037429200759934716359206670781336487311666933890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (43522319541590058142444037429200759934716359206670781336487311666933890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1146508404433154480249900658336508500254347877091830962910473773612609 : Int) * 43522319541590058142444037429200759934716359206670781336487311666933890625 = (1146508404433154480249900658336508500254347877091830962910473773612609 : Int) * 43522319541590058142444037429200759934716359206670781336487311666933890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P03LogP2 * (q11EdgeS005G010082P03LogY ^ 2)) = q11EdgeS005G010082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 2 q11EdgeS005G010082P03LogP2 q11EdgeS005G010082P03LogP3 q11EdgeS005G010082P03LogP2_exact hBridge19
theorem q11EdgeS005G010082P03LogP4_exact : (q11EdgeS005G010082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P03LogP4 := by
  have hBridge1 : q11EdgeS005G010082P03LogP4 = N3.frac (119996797835763241321809895777009008175839016531561508707117008023309685031402021953836184321) (153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625) := by simp only [q11EdgeS005G010082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P03LogP3 = N3.frac (1146508404433154480249900658336508500254347877091830962910473773612609) (43522319541590058142444037429200759934716359206670781336487311666933890625) := by simp only [q11EdgeS005G010082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge10 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge9.trans hBridge8
  have hInt11 : (43522319541590058142444037429200759934716359206670781336487311666933890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1146508404433154480249900658336508500254347877091830962910473773612609 : Int) * (104662815703554209432769 : Int) * (153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625 : Int) = (119996797835763241321809895777009008175839016531561508707117008023309685031402021953836184321 : Int) * 43522319541590058142444037429200759934716359206670781336487311666933890625 * 3517526228217379835692225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P03LogP3 * (q11EdgeS005G010082P03LogY ^ 2)) = N3.frac (119996797835763241321809895777009008175839016531561508707117008023309685031402021953836184321) (153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119996797835763241321809895777009008175839016531561508707117008023309685031402021953836184321 : Int) * 153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625 = (119996797835763241321809895777009008175839016531561508707117008023309685031402021953836184321 : Int) * 153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P03LogP3 * (q11EdgeS005G010082P03LogY ^ 2)) = q11EdgeS005G010082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 3 q11EdgeS005G010082P03LogP3 q11EdgeS005G010082P03LogP4 q11EdgeS005G010082P03LogP3_exact hBridge19
theorem q11EdgeS005G010082P03LogP5_exact : (q11EdgeS005G010082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P03LogP5 := by
  have hBridge1 : q11EdgeS005G010082P03LogP5 = N3.frac (12559202736901140746069157948905872931405686375572127493384232732726839064106518473927193897981396429479088741414849) (538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625) := by simp only [q11EdgeS005G010082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P03LogP4 = N3.frac (119996797835763241321809895777009008175839016531561508707117008023309685031402021953836184321) (153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625) := by simp only [q11EdgeS005G010082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge10 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge9.trans hBridge8
  have hInt11 : (153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (119996797835763241321809895777009008175839016531561508707117008023309685031402021953836184321 : Int) * (104662815703554209432769 : Int) * (538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625 : Int) = (12559202736901140746069157948905872931405686375572127493384232732726839064106518473927193897981396429479088741414849 : Int) * 153090900500400841010987221800749435498643170436045494894302869275734733515922405918613859312890625 * 3517526228217379835692225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P03LogP4 * (q11EdgeS005G010082P03LogY ^ 2)) = N3.frac (12559202736901140746069157948905872931405686375572127493384232732726839064106518473927193897981396429479088741414849) (538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12559202736901140746069157948905872931405686375572127493384232732726839064106518473927193897981396429479088741414849 : Int) * 538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625 = (12559202736901140746069157948905872931405686375572127493384232732726839064106518473927193897981396429479088741414849 : Int) * 538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P03LogP4 * (q11EdgeS005G010082P03LogY ^ 2)) = q11EdgeS005G010082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 4 q11EdgeS005G010082P03LogP4 q11EdgeS005G010082P03LogP5 q11EdgeS005G010082P03LogP4_exact hBridge19
theorem q11EdgeS005G010082P03LogP6_exact : (q11EdgeS005G010082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P03LogP6 := by
  have hBridge1 : q11EdgeS005G010082P03LogP6 = N3.frac (1314481521435857719861149053656440890607358305174210757715720242547404239031294369657947530015603687867156249004380692036100384582803786881) (1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625) := by simp only [q11EdgeS005G010082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P03LogP5 = N3.frac (12559202736901140746069157948905872931405686375572127493384232732726839064106518473927193897981396429479088741414849) (538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625) := by simp only [q11EdgeS005G010082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge10 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge9.trans hBridge8
  have hInt11 : (538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12559202736901140746069157948905872931405686375572127493384232732726839064106518473927193897981396429479088741414849 : Int) * (104662815703554209432769 : Int) * (1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625 : Int) = (1314481521435857719861149053656440890607358305174210757715720242547404239031294369657947530015603687867156249004380692036100384582803786881 : Int) * 538501257811577157566157489708709137053657555197926197993263146840760781979242307991442341916845523535974356198412587890625 * 3517526228217379835692225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P03LogP5 * (q11EdgeS005G010082P03LogY ^ 2)) = N3.frac (1314481521435857719861149053656440890607358305174210757715720242547404239031294369657947530015603687867156249004380692036100384582803786881) (1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1314481521435857719861149053656440890607358305174210757715720242547404239031294369657947530015603687867156249004380692036100384582803786881 : Int) * 1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625 = (1314481521435857719861149053656440890607358305174210757715720242547404239031294369657947530015603687867156249004380692036100384582803786881 : Int) * 1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P03LogP5 * (q11EdgeS005G010082P03LogY ^ 2)) = q11EdgeS005G010082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03LogY ^ 2) 5 q11EdgeS005G010082P03LogP5 q11EdgeS005G010082P03LogP6 q11EdgeS005G010082P03LogP5_exact hBridge19
def q11EdgeS005G010082P03LogPositive : QI := ⟨((189485576415 : Rat) / 549755813888), ((378971153375 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P03LogPositive_exact : logPos q11EdgeS005G010082P03LogArgument q11EdgeS005G010082P03LogK = q11EdgeS005G010082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P03LogArgument q11EdgeS005G010082P03LogK q11EdgeS005G010082P03LogDown q11EdgeS005G010082P03LogUp q11EdgeS005G010082P03LogY q11EdgeS005G010082P03LogH0 q11EdgeS005G010082P03LogP6 q11EdgeS005G010082P03LogPositive
    q11EdgeS005G010082P03LogDown_exact q11EdgeS005G010082P03LogUp_exact q11EdgeS005G010082P03LogY_exact q11EdgeS005G010082P03LogH0_exact q11EdgeS005G010082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P03LogDown = N3.frac (775995297889) (1099511627776) := by simp only [q11EdgeS005G010082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P03LogUp = N3.frac (387997648945) (549755813888) := by simp only [q11EdgeS005G010082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P03LogY = N3.frac (-323516329887) (1875506925665) := by simp only [q11EdgeS005G010082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P03LogH0 = N3.frac (41883353715318243502996999015090127944315044880407393072938334854724307180674559222903404510233145195026073615703946273107868) (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125) := by simp only [q11EdgeS005G010082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P03LogP6 = N3.frac (1314481521435857719861149053656440890607358305174210757715720242547404239031294369657947530015603687867156249004380692036100384582803786881) (1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625) := by simp only [q11EdgeS005G010082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (775995297889 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1875506925665 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-323516329887 : Int) * 1 < (0 : Int) * 1875506925665 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082P03LogY) = N3.frac (323516329887) (1875506925665) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-323516329887) (1875506925665))
  have hInt18 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-323516329887 : Int) * (41883353715318243502996999015090127944315044880407393072938334854724307180674559222903404510233145195026073615703946273107868 : Int) * (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 : Int) = (-13549948877338803950304971606536911923070063225787088640338396991269459182300633612745136179467989868195624183424424746218489220623250916 : Int) * 1875506925665 * 41464596851491441132594126707570603553131631750240317245481262306738580212401657715341060327597105312270025427277769267578125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0) = N3.frac (-13549948877338803950304971606536911923070063225787088640338396991269459182300633612745136179467989868195624183424424746218489220623250916) (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-13549948877338803950304971606536911923070063225787088640338396991269459182300633612745136179467989868195624183424424746218489220623250916 : Int) * (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 : Int) = (-27099897754677607900609943213073823846140126451574177280676793982538918364601267225490272358935979736391248366848849492436978441246501832 : Int) * 1 * 77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) = N3.frac (-27099897754677607900609943213073823846140126451574177280676793982538918364601267225490272358935979736391248366848849492436978441246501832) (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3552570773965953321527893521725288759935438499637562494811095089305865027679673796887117496912617855947661116204444635711427354478810627453040570090347900390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (323516329887 : Int) * (1314481521435857719861149053656440890607358305174210757715720242547404239031294369657947530015603687867156249004380692036100384582803786881 : Int) * (3552570773965953321527893521725288759935438499637562494811095089305865027679673796887117496912617855947661116204444635711427354478810627453040570090347900390625 : Int) = (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447 : Int) * 1875506925665 * 1894192298280271848727784752019143784202613852328390780542020776727028726463486501810116735884027848409454738223457764514960637149533214199462890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) = N3.frac (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447) (3552570773965953321527893521725288759935438499637562494811095089305865027679673796887117496912617855947661116204444635711427354478810627453040570090347900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1875506925665 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-323516329887 : Int) * (-323516329887 : Int) * (3517526228217379835692225 : Int) = (104662815703554209432769 : Int) * 1875506925665 * 1875506925665 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) = N3.frac (104662815703554209432769) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082P03LogY ^ 2) = (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogY) := pow_two q11EdgeS005G010082P03LogY
  have hBridge39 : (q11EdgeS005G010082P03LogY ^ 2) = N3.frac (104662815703554209432769) (3517526228217379835692225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3517526228217379835692225 - (104662815703554209432769 : Int) * 1) * (3517526228217379835692225 : Int) = (3412863412513825626259456 : Int) * 1 * 3517526228217379835692225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2)) = N3.frac (3412863412513825626259456) (3517526228217379835692225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3552570773965953321527893521725288759935438499637562494811095089305865027679673796887117496912617855947661116204444635711427354478810627453040570090347900390625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3517526228217379835692225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3446865219532073701550062407533992421939592086714317575376557663131227313010857255018117721932091267913181764565629916737062963824923601481899599462400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3412863412513825626259456 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447 : Int) * 3517526228217379835692225 * (3446865219532073701550062407533992421939592086714317575376557663131227313010857255018117721932091267913181764565629916737062963824923601481899599462400000000000 : Int) = (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447 : Int) * 3552570773965953321527893521725288759935438499637562494811095089305865027679673796887117496912617855947661116204444635711427354478810627453040570090347900390625 * (3412863412513825626259456 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))) = N3.frac (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447) (3446865219532073701550062407533992421939592086714317575376557663131227313010857255018117721932091267913181764565629916737062963824923601481899599462400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3446865219532073701550062407533992421939592086714317575376557663131227313010857255018117721932091267913181764565629916737062963824923601481899599462400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447 : Int) * (1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000 : Int) = (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447 : Int) * 1 * 3446865219532073701550062407533992421939592086714317575376557663131227313010857255018117721932091267913181764565629916737062963824923601481899599462400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2)))) = N3.frac (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447) (1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G010082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G010082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((387997648945 : Int) * 1099511627776 - (775995297889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082P03LogUp - q11EdgeS005G010082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (775995297889 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (775995297889 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (775995297889 : Int) = (1 : Int) * 1099511627776 * (775995297889 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P03LogUp - q11EdgeS005G010082P03LogDown) / q11EdgeS005G010082P03LogDown) = N3.frac (1) (775995297889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (541650248783611581672152664041055952019078756483678476130601918492050006330277568645704213446471484957785705860313272630109894315345137375727079915520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-27099897754677607900609943213073823846140126451574177280676793982538918364601267225490272358935979736391248366848849492436978441246501832 : Int) * 1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000 - (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447 : Int) * 77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125) * (541650248783611581672152664041055952019078756483678476130601918492050006330277568645704213446471484957785705860313272630109894315345137375727079915520000000000 : Int) = (-188751529786314780353053838139378176787994176587750971156499290768291371979937639034524062419464799612995649192543832190405632163443926663557401998619409772327 : Int) * 77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 * 1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) = N3.frac (-188751529786314780353053838139378176787994176587750971156499290768291371979937639034524062419464799612995649192543832190405632163443926663557401998619409772327) (541650248783611581672152664041055952019078756483678476130601918492050006330277568645704213446471484957785705860313272630109894315345137375727079915520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (541650248783611581672152664041055952019078756483678476130601918492050006330277568645704213446471484957785705860313272630109894315345137375727079915520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (26447766053887284261335579298879685157181579906429613092314546801369629215345584406528526047190990476454380168960609015142084683366461785924173824000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-188751529786314780353053838139378176787994176587750971156499290768291371979937639034524062419464799612995649192543832190405632163443926663557401998619409772327 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 541650248783611581672152664041055952019078756483678476130601918492050006330277568645704213446471484957785705860313272630109894315345137375727079915520000000000) * (26447766053887284261335579298879685157181579906429613092314546801369629215345584406528526047190990476454380168960609015142084683366461785924173824000000000000000000000 : Int) = (9115811182013600285609027365640891127694115933181154335286605467009564574187556696227847368939858133889209935566238520549760243884489658118140928391395879390367803733 : Int) * 541650248783611581672152664041055952019078756483678476130601918492050006330277568645704213446471484957785705860313272630109894315345137375727079915520000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) + ((q11EdgeS005G010082P03LogK : Rat) * L2.lo)) = N3.frac (9115811182013600285609027365640891127694115933181154335286605467009564574187556696227847368939858133889209935566238520549760243884489658118140928391395879390367803733) (26447766053887284261335579298879685157181579906429613092314546801369629215345584406528526047190990476454380168960609015142084683366461785924173824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-27099897754677607900609943213073823846140126451574177280676793982538918364601267225490272358935979736391248366848849492436978441246501832 : Int) * 1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000 + (425256237519208608009395129077594994728046209246349186498023180553769683029990430610866276471864876941484700485474739272884405731737918783986438812447 : Int) * 77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125) * (18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000 : Int) = (-6606303533165380086934294958671543347872706296554267387057793073933688047114884339548552711242209904073820429026370715983752861717080507126274856703977688157611 : Int) * 77767138564879351328651936207551211150862432146958120522006843382274720787008435767848939761952944740968795191445107069034667978955078125 * 1723432609766036850775031203766996210969796043357158787688278831565613656505428627509058860966045633956590882282814958368531481912461800740949799731200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) = N3.frac (-6606303533165380086934294958671543347872706296554267387057793073933688047114884339548552711242209904073820429026370715983752861717080507126274856703977688157611) (18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (775995297889 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6606303533165380086934294958671543347872706296554267387057793073933688047114884339548552711242209904073820429026370715983752861717080507126274856703977688157611 : Int) * 775995297889 + (1 : Int) * 18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000) * (18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000 : Int) = (-6606303533140949837474022890053138468236335226738448805607464995778815665629896804783369982955195296015608814104982379219133612796159103642127256115177688157611 : Int) * 18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000 * 775995297889 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) + ((q11EdgeS005G010082P03LogUp - q11EdgeS005G010082P03LogDown) / q11EdgeS005G010082P03LogDown)) = N3.frac (-6606303533140949837474022890053138468236335226738448805607464995778815665629896804783369982955195296015608814104982379219133612796159103642127256115177688157611) (18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (185134362377210989829349055092157796100271059345007291646201827609587404507419090845699682330336933335180661182724263105994592783565232501469216768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6606303533140949837474022890053138468236335226738448805607464995778815665629896804783369982955195296015608814104982379219133612796159103642127256115177688157611 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000) * (185134362377210989829349055092157796100271059345007291646201827609587404507419090845699682330336933335180661182724263105994592783565232501469216768000000000000000000000 : Int) = (63810678365697423433851269718983543799151646464634019245352702503327802608497385433870263144567604645640861688657793173326700736776283994760928492270422851845703999149 : Int) * 18957758707426405358525343241436958320667756476928746664571067147221750221559714902599647470626501973522499705110964542053846301037079808150447797043200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) + ((q11EdgeS005G010082P03LogUp - q11EdgeS005G010082P03LogDown) / q11EdgeS005G010082P03LogDown)) + ((q11EdgeS005G010082P03LogK : Rat) * L2.hi)) = N3.frac (63810678365697423433851269718983543799151646464634019245352702503327802608497385433870263144567604645640861688657793173326700736776283994760928492270422851845703999149) (185134362377210989829349055092157796100271059345007291646201827609587404507419090845699682330336933335180661182724263105994592783565232501469216768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26447766053887284261335579298879685157181579906429613092314546801369629215345584406528526047190990476454380168960609015142084683366461785924173824000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (378971152830 : Int) * 26447766053887284261335579298879685157181579906429613092314546801369629215345584406528526047190990476454380168960609015142084683366461785924173824000000000000000000000 ≤ (9115811182013600285609027365640891127694115933181154335286605467009564574187556696227847368939858133889209935566238520549760243884489658118140928391395879390367803733 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9115811182013600285609027365640891127694115933181154335286605467009564574187556696227847368939858133889209935566238520549760243884489658118140928391395879390367803733 : Int) * 1099511627776 < ((378971152830 : Int)+1) * 26447766053887284261335579298879685157181579906429613092314546801369629215345584406528526047190990476454380168960609015142084683366461785924173824000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) + ((q11EdgeS005G010082P03LogK : Rat) * L2.lo))) = N3.frac (378971152830) 1099511627776 := root129_rdn_cert (378971152830 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (185134362377210989829349055092157796100271059345007291646201827609587404507419090845699682330336933335180661182724263105994592783565232501469216768000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((378971153375 : Int)-1) * 185134362377210989829349055092157796100271059345007291646201827609587404507419090845699682330336933335180661182724263105994592783565232501469216768000000000000000000000 < (63810678365697423433851269718983543799151646464634019245352702503327802608497385433870263144567604645640861688657793173326700736776283994760928492270422851845703999149 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (63810678365697423433851269718983543799151646464634019245352702503327802608497385433870263144567604645640861688657793173326700736776283994760928492270422851845703999149 : Int) * 1099511627776 ≤ (378971153375 : Int) * 185134362377210989829349055092157796100271059345007291646201827609587404507419090845699682330336933335180661182724263105994592783565232501469216768000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) + ((q11EdgeS005G010082P03LogUp - q11EdgeS005G010082P03LogDown) / q11EdgeS005G010082P03LogDown)) + ((q11EdgeS005G010082P03LogK : Rat) * L2.hi))) = N3.frac (378971153375) 1099511627776 := root129_rup_cert (378971153375 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082P03LogPositive.lo = N3.frac (189485576415) (549755813888) := by simp only [q11EdgeS005G010082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082P03LogPositive.hi = N3.frac (378971153375) (1099511627776) := by simp only [q11EdgeS005G010082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (378971152830 : Int) * 549755813888 = (189485576415 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) + ((q11EdgeS005G010082P03LogK : Rat) * L2.lo))) = q11EdgeS005G010082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (378971153375 : Int) * 1099511627776 = (378971153375 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082P03LogY * q11EdgeS005G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P03LogY) * q11EdgeS005G010082P03LogP6) / ((1 : Rat) - (q11EdgeS005G010082P03LogY ^ 2))))) + ((q11EdgeS005G010082P03LogUp - q11EdgeS005G010082P03LogDown) / q11EdgeS005G010082P03LogDown)) + ((q11EdgeS005G010082P03LogK : Rat) * L2.hi))) = q11EdgeS005G010082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082P03LogValue : QI := ⟨((189485576415 : Rat) / 549755813888), ((378971153375 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P03LogValue_exact : logI q11EdgeS005G010082P03LogArgument = q11EdgeS005G010082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P03LogArgument q11EdgeS005G010082P03LogK q11EdgeS005G010082P03LogPositive q11EdgeS005G010082P03LogValue q11EdgeS005G010082P03LogK_exact q11EdgeS005G010082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P03LogArgument = N3.frac (11454776298190134273449322755455250675417521) (8115164980826004678992671163683932751562500) := by simp only [q11EdgeS005G010082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8115164980826004678992671163683932751562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8115164980826004678992671163683932751562500 < (11454776298190134273449322755455250675417521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P03LogPositive.lo = N3.frac (189485576415) (549755813888) := by simp only [q11EdgeS005G010082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P03LogPositive.hi = N3.frac (378971153375) (1099511627776) := by simp only [q11EdgeS005G010082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P03LogValue.lo = N3.frac (189485576415) (549755813888) := by simp only [q11EdgeS005G010082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P03LogValue.hi = N3.frac (378971153375) (1099511627776) := by simp only [q11EdgeS005G010082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (189485576415 : Int) * 549755813888 = (189485576415 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P03LogPositive.lo = q11EdgeS005G010082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (378971153375 : Int) * 1099511627776 = (378971153375 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P03LogPositive.hi = q11EdgeS005G010082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P03AtanMagnitude : Rat := ((987427787921501172039 : Rat) / 3237246154037500000000)
def q11EdgeS005G010082P03AtanReduced : Rat := ((987427787921501172039 : Rat) / 3237246154037500000000)
def q11EdgeS005G010082P03AtanRatio : Rat := ((712464997648504688156 : Rat) / 13936412404071501172039)
def q11EdgeS005G010082P03AtanDown : Rat := ((28104921359 : Rat) / 549755813888)
def q11EdgeS005G010082P03AtanUp : Rat := ((56209842719 : Rat) / 1099511627776)
def q11EdgeS005G010082P03AtanIndex : Nat := 1
theorem q11EdgeS005G010082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P03AtanArgument = q11EdgeS005G010082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P03AtanArgument = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (3237246154037500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 3237246154037500000000 ≤ (987427787921501172039 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P03AtanMagnitude = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (987427787921501172039 : Int) * 3237246154037500000000 = (987427787921501172039 : Int) * 3237246154037500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P03AtanArgument = q11EdgeS005G010082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P03AtanMagnitude = q11EdgeS005G010082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P03AtanMagnitude = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3237246154037500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (987427787921501172039 : Int) * 1 ≤ (1 : Int) * 3237246154037500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P03AtanReduced = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (987427787921501172039 : Int) * 3237246154037500000000 = (987427787921501172039 : Int) * 3237246154037500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P03AtanMagnitude = q11EdgeS005G010082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P03AtanIndex_exact : atIdx q11EdgeS005G010082P03AtanReduced = q11EdgeS005G010082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P03AtanReduced = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3237246154037500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3237246154037500000000 ≤ (987427787921501172039 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3237246154037500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (987427787921501172039 : Int) * 8 < (3 : Int) * 3237246154037500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G010082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G010082P03AtanIndex]
theorem q11EdgeS005G010082P03AtanRatio_exact : (q11EdgeS005G010082P03AtanReduced - (q11EdgeS005G010082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P03AtanReduced * ((q11EdgeS005G010082P03AtanIndex : Rat) / 4)) = q11EdgeS005G010082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P03AtanReduced = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G010082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G010082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((987427787921501172039 : Int) * 4 - (1 : Int) * 3237246154037500000000) * (3237246154037500000000 : Int) = (178116249412126172039 : Int) * 3237246154037500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P03AtanReduced - ((q11EdgeS005G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (178116249412126172039) (3237246154037500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (987427787921501172039 : Int) * (1 : Int) * (12948984616150000000000 : Int) = (987427787921501172039 : Int) * 3237246154037500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P03AtanReduced * ((q11EdgeS005G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (987427787921501172039) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 12948984616150000000000 + (987427787921501172039 : Int) * 1) * (12948984616150000000000 : Int) = (13936412404071501172039 : Int) * 1 * 12948984616150000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P03AtanReduced * ((q11EdgeS005G010082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13936412404071501172039) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3237246154037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13936412404071501172039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13936412404071501172039 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (178116249412126172039 : Int) * 12948984616150000000000 * (13936412404071501172039 : Int) = (712464997648504688156 : Int) * 3237246154037500000000 * (13936412404071501172039 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P03AtanReduced - ((q11EdgeS005G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P03AtanReduced * ((q11EdgeS005G010082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (712464997648504688156) (13936412404071501172039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P03AtanRatio = N3.frac (712464997648504688156) (13936412404071501172039) := by simp only [q11EdgeS005G010082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (13936412404071501172039 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (13936412404071501172039 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (712464997648504688156 : Int) * 13936412404071501172039 = (712464997648504688156 : Int) * 13936412404071501172039 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P03AtanReduced - ((q11EdgeS005G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P03AtanReduced * ((q11EdgeS005G010082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P03AtanDown_exact : rdn q11EdgeS005G010082P03AtanRatio = q11EdgeS005G010082P03AtanDown := by
  have hBridge1 : q11EdgeS005G010082P03AtanRatio = N3.frac (712464997648504688156) (13936412404071501172039) := by simp only [q11EdgeS005G010082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13936412404071501172039 : Nat) := by decide +kernel
  have hInt3 : (56209842718 : Int) * 13936412404071501172039 ≤ (712464997648504688156 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (712464997648504688156 : Int) * 1099511627776 < ((56209842718 : Int)+1) * 13936412404071501172039 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P03AtanRatio) = N3.frac (56209842718) 1099511627776 := root129_rdn_cert (56209842718 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56209842718 : Int) * 549755813888 = (28104921359 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P03AtanRatio) = q11EdgeS005G010082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P03AtanUp_exact : rup q11EdgeS005G010082P03AtanRatio = q11EdgeS005G010082P03AtanUp := by
  have hBridge1 : q11EdgeS005G010082P03AtanRatio = N3.frac (712464997648504688156) (13936412404071501172039) := by simp only [q11EdgeS005G010082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13936412404071501172039 : Nat) := by decide +kernel
  have hInt3 : ((56209842719 : Int)-1) * 13936412404071501172039 < (712464997648504688156 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (712464997648504688156 : Int) * 1099511627776 ≤ (56209842719 : Int) * 13936412404071501172039 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P03AtanRatio) = N3.frac (56209842719) 1099511627776 := root129_rup_cert (56209842719 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P03AtanUp = N3.frac (56209842719) (1099511627776) := by simp only [q11EdgeS005G010082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56209842719 : Int) * 1099511627776 = (56209842719 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P03AtanRatio) = q11EdgeS005G010082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P03AtanH0 : Rat := ((8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G010082P03AtanH1 : Rat := ((9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G010082P03AtanH2 : Rat := ((19095998430679492186184423076625628793504756194837035213985291338858668517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G010082P03AtanH3 : Rat := ((9024698587514274401348655195768892256383345700479 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G010082P03AtanH4 : Rat := ((3317437024498870060780055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G010082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P03AtanP1 : Rat := ((789886604595574406881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G010082P03AtanP2 : Rat := ((623920848119525307715803518379654940148161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G010082P03AtanP3 : Rat := ((492826720257522920463167807602265916734750122291426541837895841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G010082P03AtanP4 : Rat := ((389277224718187766709296447562193312493651188996300145733258043639699711152631681921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G010082P03AtanP5 : Rat := ((307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G010082P03AtanP6 : Rat := ((242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G010082P03AtanH6_exact : hsum (-q11EdgeS005G010082P03AtanDown ^ 2) 6 0 = q11EdgeS005G010082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge8 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (-789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P03AtanH5_exact : hsum (-q11EdgeS005G010082P03AtanDown ^ 2) 5 1 = q11EdgeS005G010082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge8 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (-789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-789886604595574406881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH6)) = q11EdgeS005G010082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P03AtanDown ^ 2) 5 0 q11EdgeS005G010082P03AtanH6 q11EdgeS005G010082P03AtanH5 q11EdgeS005G010082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9fed54f273d9b0b : q11EdgeS005G010082P03AtanH4 = N3.frac (3317437024498870060780055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanH4_exact : hsum (-q11EdgeS005G010082P03AtanDown ^ 2) 4 2 = q11EdgeS005G010082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge8 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (-789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P03AtanH4 = N3.frac (3317437024498870060780055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d9fed54f273d9b0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-789886604595574406881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-789886604595574406881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH5) = N3.frac (-789886604595574406881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-789886604595574406881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317437024498870060780055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH5)) = N3.frac (3317437024498870060780055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317437024498870060780055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317437024498870060780055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH5)) = q11EdgeS005G010082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P03AtanDown ^ 2) 4 1 q11EdgeS005G010082P03AtanH5 q11EdgeS005G010082P03AtanH4 q11EdgeS005G010082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80dcd9f2f819dd67 : q11EdgeS005G010082P03AtanH3 = N3.frac (9024698587514274401348655195768892256383345700479) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanH3_exact : hsum (-q11EdgeS005G010082P03AtanDown ^ 2) 3 3 = q11EdgeS005G010082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge8 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (-789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P03AtanH3 = N3.frac (9024698587514274401348655195768892256383345700479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80dcd9f2f819dd67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P03AtanH4 = N3.frac (3317437024498870060780055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d9fed54f273d9b0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-789886604595574406881 : Int) * (3317437024498870060780055 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2620399067241057862377815237586989676819558455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH4) = N3.frac (-2620399067241057862377815237586989676819558455) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2620399067241057862377815237586989676819558455 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024698587514274401348655195768892256383345700479 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH4)) = N3.frac (9024698587514274401348655195768892256383345700479) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024698587514274401348655195768892256383345700479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024698587514274401348655195768892256383345700479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH4)) = q11EdgeS005G010082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P03AtanDown ^ 2) 3 2 q11EdgeS005G010082P03AtanH4 q11EdgeS005G010082P03AtanH3 q11EdgeS005G010082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3cd5b8f446cadc31 : q11EdgeS005G010082P03AtanH2 = N3.frac (19095998430679492186184423076625628793504756194837035213985291338858668517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanH2_exact : hsum (-q11EdgeS005G010082P03AtanDown ^ 2) 2 4 = q11EdgeS005G010082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge8 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (-789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P03AtanH2 = N3.frac (19095998430679492186184423076625628793504756194837035213985291338858668517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cd5b8f446cadc31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P03AtanH3 = N3.frac (9024698587514274401348655195768892256383345700479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80dcd9f2f819dd67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-789886604595574406881 : Int) * (9024698587514274401348655195768892256383345700479 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7128488524790126516944034721257152137943575203855263385045161902595999 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH3) = N3.frac (-7128488524790126516944034721257152137943575203855263385045161902595999) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7128488524790126516944034721257152137943575203855263385045161902595999 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19095998430679492186184423076625628793504756194837035213985291338858668517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH3)) = N3.frac (19095998430679492186184423076625628793504756194837035213985291338858668517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19095998430679492186184423076625628793504756194837035213985291338858668517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19095998430679492186184423076625628793504756194837035213985291338858668517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH3)) = q11EdgeS005G010082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P03AtanDown ^ 2) 2 3 q11EdgeS005G010082P03AtanH3 q11EdgeS005G010082P03AtanH2 q11EdgeS005G010082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_720aa094ecc22a98 : q11EdgeS005G010082P03AtanH1 = N3.frac (9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanH1_exact : hsum (-q11EdgeS005G010082P03AtanDown ^ 2) 1 5 = q11EdgeS005G010082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge8 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (-789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P03AtanH1 = N3.frac (9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_720aa094ecc22a98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P03AtanH2 = N3.frac (19095998430679492186184423076625628793504756194837035213985291338858668517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cd5b8f446cadc31
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-789886604595574406881 : Int) * (19095998430679492186184423076625628793504756194837035213985291338858668517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-15083673361771841434542195014292111503408567212163058874595832803623487716253584157497662865477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH2) = N3.frac (-15083673361771841434542195014292111503408567212163058874595832803623487716253584157497662865477) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-15083673361771841434542195014292111503408567212163058874595832803623487716253584157497662865477 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH2)) = N3.frac (9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH2)) = q11EdgeS005G010082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P03AtanDown ^ 2) 1 4 q11EdgeS005G010082P03AtanH2 q11EdgeS005G010082P03AtanH1 q11EdgeS005G010082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68572851eb44285e : q11EdgeS005G010082P03AtanH0 = N3.frac (8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanH0_exact : hsum (-q11EdgeS005G010082P03AtanDown ^ 2) 0 6 = q11EdgeS005G010082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge8 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (-789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P03AtanH0 = N3.frac (8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68572851eb44285e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P03AtanH1 = N3.frac (9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_720aa094ecc22a98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-789886604595574406881 : Int) * (9621889086359521694371122143367866843051762227014141430534908296238031915708120772391413315305403 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7600201300219736199914470706145978690213080204556416438876707575657161876639993873918722638519097583761753231099678043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH1) = N3.frac (-7600201300219736199914470706145978690213080204556416438876707575657161876639993873918722638519097583761753231099678043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7600201300219736199914470706145978690213080204556416438876707575657161876639993873918722638519097583761753231099678043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH1)) = N3.frac (8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P03AtanDown ^ 2)) * q11EdgeS005G010082P03AtanH1)) = q11EdgeS005G010082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P03AtanDown ^ 2) 0 5 q11EdgeS005G010082P03AtanH1 q11EdgeS005G010082P03AtanH0 q11EdgeS005G010082P03AtanH1_exact hBridge33
theorem q11EdgeS005G010082P03AtanP0_exact : (q11EdgeS005G010082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_987954476efe190c : q11EdgeS005G010082P03AtanP1 = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanP1_exact : (q11EdgeS005G010082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P03AtanP1 = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_987954476efe190c
  have hBridge2 : q11EdgeS005G010082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge10 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (789886604595574406881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P03AtanP0 * (q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (789886604595574406881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (789886604595574406881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P03AtanP0 * (q11EdgeS005G010082P03AtanDown ^ 2)) = q11EdgeS005G010082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03AtanDown ^ 2) 0 q11EdgeS005G010082P03AtanP0 q11EdgeS005G010082P03AtanP1 q11EdgeS005G010082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4e2672b18a51d38b : q11EdgeS005G010082P03AtanP2 = N3.frac (623920848119525307715803518379654940148161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanP2_exact : (q11EdgeS005G010082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P03AtanP2 = N3.frac (623920848119525307715803518379654940148161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e2672b18a51d38b
  have hBridge2 : q11EdgeS005G010082P03AtanP1 = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_987954476efe190c
  have hBridge3 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge10 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (789886604595574406881 : Int) * (789886604595574406881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (623920848119525307715803518379654940148161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P03AtanP1 * (q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (623920848119525307715803518379654940148161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623920848119525307715803518379654940148161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (623920848119525307715803518379654940148161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P03AtanP1 * (q11EdgeS005G010082P03AtanDown ^ 2)) = q11EdgeS005G010082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03AtanDown ^ 2) 1 q11EdgeS005G010082P03AtanP1 q11EdgeS005G010082P03AtanP2 q11EdgeS005G010082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50de6d4f2812c357 : q11EdgeS005G010082P03AtanP3 = N3.frac (492826720257522920463167807602265916734750122291426541837895841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanP3_exact : (q11EdgeS005G010082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P03AtanP3 = N3.frac (492826720257522920463167807602265916734750122291426541837895841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50de6d4f2812c357
  have hBridge2 : q11EdgeS005G010082P03AtanP2 = N3.frac (623920848119525307715803518379654940148161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e2672b18a51d38b
  have hBridge3 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge10 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623920848119525307715803518379654940148161 : Int) * (789886604595574406881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (492826720257522920463167807602265916734750122291426541837895841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P03AtanP2 * (q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (492826720257522920463167807602265916734750122291426541837895841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (492826720257522920463167807602265916734750122291426541837895841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (492826720257522920463167807602265916734750122291426541837895841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P03AtanP2 * (q11EdgeS005G010082P03AtanDown ^ 2)) = q11EdgeS005G010082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03AtanDown ^ 2) 2 q11EdgeS005G010082P03AtanP2 q11EdgeS005G010082P03AtanP3 q11EdgeS005G010082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1491203e8e3918eb : q11EdgeS005G010082P03AtanP4 = N3.frac (389277224718187766709296447562193312493651188996300145733258043639699711152631681921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanP4_exact : (q11EdgeS005G010082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P03AtanP4 = N3.frac (389277224718187766709296447562193312493651188996300145733258043639699711152631681921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1491203e8e3918eb
  have hBridge2 : q11EdgeS005G010082P03AtanP3 = N3.frac (492826720257522920463167807602265916734750122291426541837895841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50de6d4f2812c357
  have hBridge3 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge10 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (492826720257522920463167807602265916734750122291426541837895841 : Int) * (789886604595574406881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (389277224718187766709296447562193312493651188996300145733258043639699711152631681921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P03AtanP3 * (q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (389277224718187766709296447562193312493651188996300145733258043639699711152631681921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389277224718187766709296447562193312493651188996300145733258043639699711152631681921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (389277224718187766709296447562193312493651188996300145733258043639699711152631681921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P03AtanP3 * (q11EdgeS005G010082P03AtanDown ^ 2)) = q11EdgeS005G010082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03AtanDown ^ 2) 3 q11EdgeS005G010082P03AtanP3 q11EdgeS005G010082P03AtanP4 q11EdgeS005G010082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d52812bd4f0b172 : q11EdgeS005G010082P03AtanP5 = N3.frac (307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanP5_exact : (q11EdgeS005G010082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P03AtanP5 = N3.frac (307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d52812bd4f0b172
  have hBridge2 : q11EdgeS005G010082P03AtanP4 = N3.frac (389277224718187766709296447562193312493651188996300145733258043639699711152631681921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1491203e8e3918eb
  have hBridge3 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge10 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (389277224718187766709296447562193312493651188996300145733258043639699711152631681921 : Int) * (789886604595574406881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P03AtanP4 * (q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P03AtanP4 * (q11EdgeS005G010082P03AtanDown ^ 2)) = q11EdgeS005G010082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03AtanDown ^ 2) 4 q11EdgeS005G010082P03AtanP4 q11EdgeS005G010082P03AtanP5 q11EdgeS005G010082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3eea083f36977e0 : q11EdgeS005G010082P03AtanP6 = N3.frac (242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanP6_exact : (q11EdgeS005G010082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P03AtanP6 = N3.frac (242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3eea083f36977e0
  have hBridge2 : q11EdgeS005G010082P03AtanP5 = N3.frac (307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d52812bd4f0b172
  have hBridge3 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28104921359 : Int) * (28104921359 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789886604595574406881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P03AtanDown ^ 2) = (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanDown) := pow_two q11EdgeS005G010082P03AtanDown
  have hBridge10 : (q11EdgeS005G010082P03AtanDown ^ 2) = N3.frac (789886604595574406881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307484865279037744304166857725244183302774509684720684642520178944785226598569734830062521106349025698401 : Int) * (789886604595574406881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P03AtanP5 * (q11EdgeS005G010082P03AtanDown ^ 2)) = N3.frac (242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P03AtanP5 * (q11EdgeS005G010082P03AtanDown ^ 2)) = q11EdgeS005G010082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P03AtanDown ^ 2) 5 q11EdgeS005G010082P03AtanP5 q11EdgeS005G010082P03AtanP6 q11EdgeS005G010082P03AtanP5_exact hBridge19
def q11EdgeS005G010082P03AtanSeries : QI := ⟨((964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481 : Rat) / (45045 * 2 ^ 507)), ((964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G010082P03AtanShifted : QI := ⟨((532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G010082P03AtanPositive : QI := ⟨((532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G010082P03AtanValue : QI := ⟨((325517839595 : Rat) / 1099511627776), ((325517839597 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_86b6f46b2440c3bc : q11EdgeS005G010082P03AtanSeries.lo = N3.frac (964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6845c524dcd790d9 : q11EdgeS005G010082P03AtanSeries.hi = N3.frac (964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanSeries_exact : atser q11EdgeS005G010082P03AtanRatio = q11EdgeS005G010082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P03AtanRatio q11EdgeS005G010082P03AtanDown q11EdgeS005G010082P03AtanUp q11EdgeS005G010082P03AtanH0 q11EdgeS005G010082P03AtanP6 q11EdgeS005G010082P03AtanSeries
    q11EdgeS005G010082P03AtanDown_exact q11EdgeS005G010082P03AtanUp_exact q11EdgeS005G010082P03AtanH0_exact q11EdgeS005G010082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P03AtanDown = N3.frac (28104921359) (549755813888) := by simp only [q11EdgeS005G010082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P03AtanUp = N3.frac (56209842719) (1099511627776) := by simp only [q11EdgeS005G010082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P03AtanH0 = N3.frac (8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68572851eb44285e
  have hBridge7 : q11EdgeS005G010082P03AtanP6 = N3.frac (242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3eea083f36977e0
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (28104921359 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28104921359 : Int) * (8730188692812219973915085461901701818724269900413861036645336837749874098170581431313308962044759794921516069899339838117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (245361266660718450921092508250511520203512879255822325988471408999025954041235236894366208468337889874314176721575693196294075641003 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanH0) = N3.frac (245361266660718450921092508250511520203512879255822325988471408999025954041235236894366208468337889874314176721575693196294075641003) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28104921359 : Int) * (242878176199786752499685797424310605366351878564074304527998330212289907235429164881472956808704288083680059023901402365097281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6826072041912352151573666008819454318611002931765226171392010684299721618161141777608842007193837623277908870183227214840875688889724879 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanP6) = N3.frac (6826072041912352151573666008819454318611002931765226171392010684299721618161141777608842007193837623277908870183227214840875688889724879) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6826072041912352151573666008819454318611002931765226171392010684299721618161141777608842007193837623277908870183227214840875688889724879 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6826072041912352151573666008819454318611002931765226171392010684299721618161141777608842007193837623277908870183227214840875688889724879 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanP6) / (13 : Rat)) = N3.frac (6826072041912352151573666008819454318611002931765226171392010684299721618161141777608842007193837623277908870183227214840875688889724879) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((245361266660718450921092508250511520203512879255822325988471408999025954041235236894366208468337889874314176721575693196294075641003 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6826072041912352151573666008819454318611002931765226171392010684299721618161141777608842007193837623277908870183227214840875688889724879 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanH0) - ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanP6) / (13 : Rat))) = N3.frac (964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((245361266660718450921092508250511520203512879255822325988471408999025954041235236894366208468337889874314176721575693196294075641003 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6826072041912352151573666008819454318611002931765226171392010684299721618161141777608842007193837623277908870183227214840875688889724879 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (964026603798351107684719998328888325622468884312505473411905048570601437537873586473845848436095524934955433307574069646333799583927704077574930642391242951 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanH0) + ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanP6) / (13 : Rat))) = N3.frac (964026603798351107684719998328888325622468884312505473411905048570601437537873586473845848436095524934955433307574069646333799583927704077574930642391242951) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((56209842719 : Int) * 549755813888 - (28104921359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082P03AtanUp - q11EdgeS005G010082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((964026603798351107684719998328888325622468884312505473411905048570601437537873586473845848436095524934955433307574069646333799583927704077574930642391242951 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanH0) + ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P03AtanUp - q11EdgeS005G010082P03AtanDown)) = N3.frac (964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082P03AtanSeries.lo = N3.frac (964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86b6f46b2440c3bc
  have hBridge52 : q11EdgeS005G010082P03AtanSeries.hi = N3.frac (964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6845c524dcd790d9
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanH0) - ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanP6) / (13 : Rat))) = q11EdgeS005G010082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanH0) + ((q11EdgeS005G010082P03AtanDown * q11EdgeS005G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P03AtanUp - q11EdgeS005G010082P03AtanDown)) = q11EdgeS005G010082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b55def9a65845f96 : q11EdgeS005G010082P03AtanShifted.lo = N3.frac (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2d5f28d99beb50b : q11EdgeS005G010082P03AtanShifted.hi = N3.frac (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanShifted_exact : atanS q11EdgeS005G010082P03AtanReduced = q11EdgeS005G010082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P03AtanReduced q11EdgeS005G010082P03AtanRatio q11EdgeS005G010082P03AtanIndex q11EdgeS005G010082P03AtanSeries q11EdgeS005G010082P03AtanShifted
    q11EdgeS005G010082P03AtanIndex_exact q11EdgeS005G010082P03AtanRatio_exact q11EdgeS005G010082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P03AtanSeries.lo = N3.frac (964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86b6f46b2440c3bc
  have hBridge9 : q11EdgeS005G010082P03AtanSeries.hi = N3.frac (964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6845c524dcd790d9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (964026603798351060380040747876287915216963443193687045437654731437584069791239544276775034579383006105680323454279340330425329214163105230306406636597831481 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G010082P03AtanSeries.lo) = N3.frac (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (964026603815516532910426037154887354823644809146788383975423557541603723334544102828232608977882535239215076354558249835831329042951807356929610917247424711 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G010082P03AtanSeries.hi) = N3.frac (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082P03AtanShifted.lo = N3.frac (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b55def9a65845f96
  have hBridge21 : q11EdgeS005G010082P03AtanShifted.hi = N3.frac (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2d5f28d99beb50b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G010082P03AtanSeries.lo) = q11EdgeS005G010082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G010082P03AtanSeries.hi) = q11EdgeS005G010082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_53158f0659868647 : q11EdgeS005G010082P03AtanPositive.lo = N3.frac (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9001bf77fb73156 : q11EdgeS005G010082P03AtanPositive.hi = N3.frac (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P03AtanPositive_exact : atanP q11EdgeS005G010082P03AtanMagnitude = q11EdgeS005G010082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P03AtanMagnitude q11EdgeS005G010082P03AtanReduced q11EdgeS005G010082P03AtanShifted q11EdgeS005G010082P03AtanPositive
    q11EdgeS005G010082P03AtanReduced_exact q11EdgeS005G010082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P03AtanMagnitude = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (3237246154037500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (987427787921501172039 : Int) * 1 ≤ (1 : Int) * 3237246154037500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P03AtanShifted.lo = N3.frac (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b55def9a65845f96
  have hBridge10 : q11EdgeS005G010082P03AtanShifted.hi = N3.frac (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2d5f28d99beb50b
  have hBridge11 : q11EdgeS005G010082P03AtanPositive.lo = N3.frac (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53158f0659868647
  have hBridge12 : q11EdgeS005G010082P03AtanPositive.hi = N3.frac (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9001bf77fb73156
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P03AtanShifted.lo = q11EdgeS005G010082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P03AtanShifted.hi = q11EdgeS005G010082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P03AtanValue_exact : atanI q11EdgeS005G010082P03AtanArgument = q11EdgeS005G010082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P03AtanArgument q11EdgeS005G010082P03AtanMagnitude q11EdgeS005G010082P03AtanPositive q11EdgeS005G010082P03AtanValue
    q11EdgeS005G010082P03AtanMagnitude_exact q11EdgeS005G010082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P03AtanArgument = N3.frac (987427787921501172039) (3237246154037500000000) := by simp only [q11EdgeS005G010082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3237246154037500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3237246154037500000000 ≤ (987427787921501172039 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P03AtanPositive.lo = N3.frac (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53158f0659868647
  have hBridge10 : q11EdgeS005G010082P03AtanPositive.hi = N3.frac (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9001bf77fb73156
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (325517839595 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 524918343402530235180386977903049491651484351581062881416695802572827202345383361089041072883258873909759443985900040833526583649239462570840655483286293812997453326057472 rfl
  have hInt13 : (532880033035884001599076194310305424837109731497338196858397719014846664473899473147857732402093360243545162709263795671589995347952448185379632937983928981144350740408297 : Int) * 1099511627776 < ((325517839595 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1275006948744463301620688826462175164251819371124135524861073480580131133336361821097444538796677072853688928652356104169039228376021859817918909034089706187002546673942527 rfl
  have hBridge14 : (rdn q11EdgeS005G010082P03AtanPositive.lo) = N3.frac (325517839595) 1099511627776 := root129_rdn_cert (325517839595 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((325517839597 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 524923307615742783126446199064781269443252920374154862839204202529303108872319678661346623184473580236615674192293661515009450940195092713648501662836976748975408518529023 rfl
  have hInt17 : (532880033037521028630796590213069359688143501410617037372918180878441308641277605264984722071360629555131760117113767424870119310787697479342818559136196585753107662411799 : Int) * 1099511627776 ≤ (325517839597 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1275001984531250753674629605300443386460050802331043543438565080623655226809425503525138988495462366526832698445962483487556361085066229675111062854539023251024591481470976 rfl
  have hBridge18 : (rup q11EdgeS005G010082P03AtanPositive.hi) = N3.frac (325517839597) 1099511627776 := root129_rup_cert (325517839597 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082P03AtanValue.lo = N3.frac (325517839595) (1099511627776) := by simp only [q11EdgeS005G010082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082P03AtanValue.hi = N3.frac (325517839597) (1099511627776) := by simp only [q11EdgeS005G010082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (325517839595 : Int) * 1099511627776 = (325517839595 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082P03AtanPositive.lo) = q11EdgeS005G010082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (325517839597 : Int) * 1099511627776 = (325517839597 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082P03AtanPositive.hi) = q11EdgeS005G010082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082P03 : EV := ⟨⟨((3404966797 : Rat) / 68719476736), ((27239734425 : Rat) / 549755813888)⟩, ⟨((189485576415 : Rat) / 1099511627776), ((378971153375 : Rat) / 2199023255552)⟩, ⟨((325517839595 : Rat) / 1099511627776), ((325517839597 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G010082P03AtU_exact : edge q11EdgeS005G010082P03U q11EdgeS005G010082Y = q11EdgeS005G010082P03 := by
  refine q11Edge082_exact q11EdgeS005G010082P03U q11EdgeS005G010082Y q11EdgeS005G010082P03LogArgument q11EdgeS005G010082P03AtanArgument q11EdgeS005G010082P03LogValue q11EdgeS005G010082P03AtanValue q11EdgeS005G010082P03
    q11EdgeS005G010082P03LogArgument_exact q11EdgeS005G010082P03AtanArgument_exact q11EdgeS005G010082P03LogValue_exact q11EdgeS005G010082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P03U = N3.frac (987427787921501172039) (2848712863878352461250) := by simp only [q11EdgeS005G010082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (2848712863878352461250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 2848712863878352461250 ≤ (987427787921501172039 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P03LogValue.lo = N3.frac (189485576415) (549755813888) := by simp only [q11EdgeS005G010082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P03LogValue.hi = N3.frac (378971153375) (1099511627776) := by simp only [q11EdgeS005G010082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (189485576415 : Int) * (1099511627776 : Int) = (189485576415 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.lo) = N3.frac (189485576415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (378971153375 : Int) * (2199023255552 : Int) = (378971153375 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.hi) = N3.frac (378971153375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P03AtanValue.lo = N3.frac (325517839595) (1099511627776) := by simp only [q11EdgeS005G010082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P03AtanValue.hi = N3.frac (325517839597) (1099511627776) := by simp only [q11EdgeS005G010082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((189485576415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-910026051361 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.lo) - (1 : Rat)) = N3.frac (-910026051361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2848712863878352461250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3132192918029318027118043463680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (987427787921501172039 : Int) * (-910026051361 : Int) * (3132192918029318027118043463680000 : Int) = (-898585010846330641022184711095079 : Int) * 2848712863878352461250 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.lo) - (1 : Rat))) = N3.frac (-898585010846330641022184711095079) (3132192918029318027118043463680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1505861979821787513037520896 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (325517839595 : Int) * (1505861979821787513037520896 : Int) = (506625660720918070487890625 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P03AtanValue.lo) = N3.frac (506625660720918070487890625) (1505861979821787513037520896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3132192918029318027118043463680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1505861979821787513037520896 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3132192918029318027118043463680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-898585010846330641022184711095079 : Int) * 1505861979821787513037520896 + (506625660720918070487890625 : Int) * 3132192918029318027118043463680000) * (3132192918029318027118043463680000 : Int) = (155196363453178945592627788904921 : Int) * 3132192918029318027118043463680000 * 1505861979821787513037520896 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P03AtanValue.lo)) = N3.frac (155196363453178945592627788904921) (3132192918029318027118043463680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((378971153375 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1820052102177 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1820052102177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2848712863878352461250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (987427787921501172039 : Int) * (-1820052102177 : Int) * (6264385836058636054236086927360000 : Int) = (-1797170021154513137627151283428903 : Int) * 2848712863878352461250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1797170021154513137627151283428903) (6264385836058636054236086927360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (325517839597 : Int) * (19576205737683237669487771648 : Int) = (6586133589412400493268046875 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P03AtanValue.hi) = N3.frac (6586133589412400493268046875) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1797170021154513137627151283428903 : Int) * 19576205737683237669487771648 + (6586133589412400493268046875 : Int) * 6264385836058636054236086927360000) * (6264385836058636054236086927360000 : Int) = (310392727457455020218623716571097 : Int) * 6264385836058636054236086927360000 * 19576205737683237669487771648 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P03AtanValue.hi)) = N3.frac (310392727457455020218623716571097) (6264385836058636054236086927360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3132192918029318027118043463680000 : Nat) := by decide +kernel
  have hInt79 : (54479468752 : Int) * 3132192918029318027118043463680000 ≤ (155196363453178945592627788904921 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (155196363453178945592627788904921 : Int) * 1099511627776 < ((54479468752 : Int)+1) * 3132192918029318027118043463680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P03AtanValue.lo))) = N3.frac (54479468752) 1099511627776 := root129_rdn_cert (54479468752 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6264385836058636054236086927360000 : Nat) := by decide +kernel
  have hInt83 : ((54479468850 : Int)-1) * 6264385836058636054236086927360000 < (310392727457455020218623716571097 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (310392727457455020218623716571097 : Int) * 1099511627776 ≤ (54479468850 : Int) * 6264385836058636054236086927360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P03AtanValue.hi))) = N3.frac (54479468850) 1099511627776 := root129_rup_cert (54479468850 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P03.g.lo = N3.frac (3404966797) (68719476736) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (54479468752 : Int) * 68719476736 = (3404966797 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P03AtanValue.lo))) = q11EdgeS005G010082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P03.g.hi = N3.frac (27239734425) (549755813888) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (54479468850 : Int) * 549755813888 = (27239734425 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P03AtanValue.hi))) = q11EdgeS005G010082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P03.l.lo = N3.frac (189485576415) (1099511627776) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (189485576415 : Int) * 1099511627776 = (189485576415 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.lo) = q11EdgeS005G010082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P03.l.hi = N3.frac (378971153375) (2199023255552) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (378971153375 : Int) * 2199023255552 = (378971153375 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P03LogValue.hi) = q11EdgeS005G010082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P03.a.lo = N3.frac (325517839595) (1099511627776) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (325517839595 : Int) * 1099511627776 = (325517839595 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P03AtanValue.lo = q11EdgeS005G010082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P03.a.hi = N3.frac (325517839597) (1099511627776) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (325517839597 : Int) * 1099511627776 = (325517839597 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P03AtanValue.hi = q11EdgeS005G010082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P03_exact : edge (q11EdgeS005G010082X - pinnedEdge 3) q11EdgeS005G010082Y = q11EdgeS005G010082P03 := by
  rw [q11EdgeS005G010082P03U_exact]
  exact q11EdgeS005G010082P03AtU_exact

end Li2Lean.P0.Q11Data
end
