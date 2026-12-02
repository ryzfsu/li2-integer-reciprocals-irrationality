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

def q11EdgeS005G010082E2U : Rat := ((-11718209599644933848719 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082E2LogArgument : Rat := ((304992638810500043675796438976585501977940961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082E2AtanArgument : Rat := ((-11718209599644933848719 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082E2U_exact : q11EdgeS005G010082X - 2 = q11EdgeS005G010082E2U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 1 - (2 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (-11718209599644933848719 : Int) * 11394851455513409845000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - (2 : Rat)) = N3.frac (-11718209599644933848719) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082E2U = N3.frac (-11718209599644933848719) (11394851455513409845000) := by simp only [q11EdgeS005G010082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-11718209599644933848719 : Int) * 11394851455513409845000 = (-11718209599644933848719 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - (2 : Rat)) = q11EdgeS005G010082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082E2LogArgument_exact : q11EdgeS005G010082E2U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082E2LogArgument := by
  have hBridge1 : q11EdgeS005G010082E2U = N3.frac (-11718209599644933848719) (11394851455513409845000) := by simp only [q11EdgeS005G010082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11718209599644933848719 : Int) * (-11718209599644933848719 : Int) * (129842639693216074863882738618942924025000000 : Int) = (137316436221210680834973938976585501977940961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E2U * q11EdgeS005G010082E2U) = N3.frac (137316436221210680834973938976585501977940961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2U ^ 2) = (q11EdgeS005G010082E2U * q11EdgeS005G010082E2U) := pow_two q11EdgeS005G010082E2U
  have hBridge8 : (q11EdgeS005G010082E2U ^ 2) = N3.frac (137316436221210680834973938976585501977940961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2589796923230000000 : Int) * (2589796923230000000 : Int) * (5193705587728642994555309544757716961 : Int) = (6707048103571574513632900000000000000 : Int) * 2278970291102681969 * 2278970291102681969 := by decide +kernel
  have hBridge14 : (q11EdgeS005G010082Y * q11EdgeS005G010082Y) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G010082Y ^ 2) = (q11EdgeS005G010082Y * q11EdgeS005G010082Y) := pow_two q11EdgeS005G010082Y
  have hBridge16 : (q11EdgeS005G010082Y ^ 2) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := hBridge15.trans hBridge14
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((137316436221210680834973938976585501977940961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (304992638810500043675796438976585501977940961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082E2U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (304992638810500043675796438976585501977940961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082E2LogArgument = N3.frac (304992638810500043675796438976585501977940961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (304992638810500043675796438976585501977940961 : Int) * 129842639693216074863882738618942924025000000 = (304992638810500043675796438976585501977940961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082E2U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082E2AtanArgument_exact : q11EdgeS005G010082E2U / q11EdgeS005G010082Y = q11EdgeS005G010082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G010082E2U = N3.frac (-11718209599644933848719) (11394851455513409845000) := by simp only [q11EdgeS005G010082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11718209599644933848719 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (-11718209599644933848719 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E2U / q11EdgeS005G010082Y) = N3.frac (-11718209599644933848719) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082E2AtanArgument = N3.frac (-11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-11718209599644933848719 : Int) * 12948984616150000000000 = (-11718209599644933848719 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082E2U / q11EdgeS005G010082Y) = q11EdgeS005G010082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082E2LogK : Int := 1
def q11EdgeS005G010082E2LogDown : Rat := ((1291343712475 : Rat) / 1099511627776)
def q11EdgeS005G010082E2LogUp : Rat := ((322835928119 : Rat) / 274877906944)
def q11EdgeS005G010082E2LogY : Rat := ((191832084699 : Rat) / 2390855340251)
theorem q11EdgeS005G010082E2LogK_exact : logRed q11EdgeS005G010082E2LogArgument = q11EdgeS005G010082E2LogK := by
  have hBridge1 : q11EdgeS005G010082E2LogArgument = N3.frac (304992638810500043675796438976585501977940961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-54332845962573862919068756575809326908995359 : Int) * 304992638810500043675796438976585501977940961 + (127624623955297033611304880189615322394255677 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082E2LogArgument.num = (304992638810500043675796438976585501977940961 : Int) ∧ q11EdgeS005G010082E2LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-54332845962573862919068756575809326908995359) (127624623955297033611304880189615322394255677) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 304992638810500043675796438976585501977940961 := by decide +kernel
  have hInt6 : (304992638810500043675796438976585501977940961 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 304992638810500043675796438976585501977940961 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 129842639693216074863882738618942924025000000 := by decide +kernel
  have hInt9 : (129842639693216074863882738618942924025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 129842639693216074863882738618942924025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (304992638810500043675796438976585501977940961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (304992638810500043675796438976585501977940961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082E2LogArgument / pow2z (1 : Int)) = N3.frac (304992638810500043675796438976585501977940961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259685279386432149727765477237885848050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (304992638810500043675796438976585501977940961 : Int) * 3 ≤ (4 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (259685279386432149727765477237885848050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 259685279386432149727765477237885848050000000 ≤ (304992638810500043675796438976585501977940961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 146 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 304992638810500043675796438976585501977940961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G010082E2LogDown_exact : rdn (q11EdgeS005G010082E2LogArgument / pow2z q11EdgeS005G010082E2LogK) = q11EdgeS005G010082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G010082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogArgument = N3.frac (304992638810500043675796438976585501977940961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (304992638810500043675796438976585501977940961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (304992638810500043675796438976585501977940961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E2LogArgument / pow2z q11EdgeS005G010082E2LogK) = N3.frac (304992638810500043675796438976585501977940961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : (1291343712475 : Int) * 259685279386432149727765477237885848050000000 ≤ (304992638810500043675796438976585501977940961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (304992638810500043675796438976585501977940961 : Int) * 1099511627776 < ((1291343712475 : Int)+1) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082E2LogArgument / pow2z q11EdgeS005G010082E2LogK)) = N3.frac (1291343712475) 1099511627776 := root129_rdn_cert (1291343712475 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082E2LogDown = N3.frac (1291343712475) (1099511627776) := by simp only [q11EdgeS005G010082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1291343712475 : Int) * 1099511627776 = (1291343712475 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082E2LogArgument / pow2z q11EdgeS005G010082E2LogK)) = q11EdgeS005G010082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082E2LogUp_exact : rup (q11EdgeS005G010082E2LogArgument / pow2z q11EdgeS005G010082E2LogK) = q11EdgeS005G010082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G010082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogArgument = N3.frac (304992638810500043675796438976585501977940961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (304992638810500043675796438976585501977940961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (304992638810500043675796438976585501977940961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E2LogArgument / pow2z q11EdgeS005G010082E2LogK) = N3.frac (304992638810500043675796438976585501977940961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : ((1291343712476 : Int)-1) * 259685279386432149727765477237885848050000000 < (304992638810500043675796438976585501977940961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (304992638810500043675796438976585501977940961 : Int) * 1099511627776 ≤ (1291343712476 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082E2LogArgument / pow2z q11EdgeS005G010082E2LogK)) = N3.frac (1291343712476) 1099511627776 := root129_rup_cert (1291343712476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082E2LogUp = N3.frac (322835928119) (274877906944) := by simp only [q11EdgeS005G010082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1291343712476 : Int) * 274877906944 = (322835928119 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082E2LogArgument / pow2z q11EdgeS005G010082E2LogK)) = q11EdgeS005G010082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082E2LogY_exact : logCoordinate q11EdgeS005G010082E2LogDown = q11EdgeS005G010082E2LogY := by
  have hBridge1 : q11EdgeS005G010082E2LogDown = N3.frac (1291343712475) (1099511627776) := by simp only [q11EdgeS005G010082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1291343712475 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (191832084699 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082E2LogDown - (1 : Rat)) = N3.frac (191832084699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1291343712475 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2390855340251 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082E2LogDown + (1 : Rat)) = N3.frac (2390855340251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (191832084699 : Int) * 1099511627776 * (2390855340251 : Int) = (191832084699 : Int) * 1099511627776 * (2390855340251 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082E2LogDown - (1 : Rat)) / (q11EdgeS005G010082E2LogDown + (1 : Rat))) = N3.frac (191832084699) (2390855340251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082E2LogDown = ((q11EdgeS005G010082E2LogDown - (1 : Rat)) / (q11EdgeS005G010082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082E2LogDown = N3.frac (191832084699) (2390855340251) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (191832084699 : Int) * 2390855340251 = (191832084699 : Int) * 2390855340251 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082E2LogDown = q11EdgeS005G010082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082E2LogH0 : Rat := ((336380073114165731876841975197407768620218181810703020664368389379424616060410405754997810425814762350180698189532234679881716 : Rat) / 335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055)
def q11EdgeS005G010082E2LogH1 : Rat := ((58948276672020953027654689307114752647339378544051731989049065451362652009467505429714981006641200183 : Rat) / 176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165)
def q11EdgeS005G010082E2LogH2 : Rat := ((2064025112483089867926453648977308281062095086065968556406619215769101327776 : Rat) / 10272649914750900959960157970458929188924399629816118650246957829294907595055)
def q11EdgeS005G010082E2LogH3 : Rat := ((51604597682245081593300684243802074274191652229953 : Rat) / 359423015966866203983035279326457607077102115346011)
def q11EdgeS005G010082E2LogH4 : Rat := ((63209277776553653577458420 : Rat) / 565902736542665773093557099)
def q11EdgeS005G010082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082E2LogP1 : Rat := ((36799548719964309920601 : Rat) / 5716189258006724980743001)
def q11EdgeS005G010082E2LogP2 : Rat := ((1354206785993026880768672936143207506924201201 : Rat) / 32674819633351473089366843575132509734282010486001)
def q11EdgeS005G010082E2LogP3 : Rat := ((49834198598056674531401655032912438304884065910525355136861658841801 : Rat) / 186775452995470926544730144917435076162261811451202157277217415078089229001)
def q11EdgeS005G010082E2LogP4 : Rat := ((1833876019229563705234748197071166850707690744544752965872406283294237406928977271929842401 : Rat) / 1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001)
def q11EdgeS005G010082E2LogP5 : Rat := ((67485809916012535254395610135604609034779389988412376725973372666259584633975406877822472785932234230750753203001 : Rat) / 6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001)
def q11EdgeS005G010082E2LogP6 : Rat := ((2483447349910553825310640540434598950842419558677139863597315993439431595568922731778319832172304569447007626500602389639525840744923601 : Rat) / 34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001)
theorem q11EdgeS005G010082E2LogH6_exact : hsum (q11EdgeS005G010082E2LogY ^ 2) 6 0 = q11EdgeS005G010082E2LogH6 := by
  have hBridge1 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge8 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082E2LogH5_exact : hsum (q11EdgeS005G010082E2LogY ^ 2) 5 1 = q11EdgeS005G010082E2LogH5 := by
  have hBridge1 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge8 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36799548719964309920601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5716189258006724980743001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH6)) = q11EdgeS005G010082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 5 0 q11EdgeS005G010082E2LogH6 q11EdgeS005G010082E2LogH5 q11EdgeS005G010082E2LogH6_exact hBridge32
theorem q11EdgeS005G010082E2LogH4_exact : hsum (q11EdgeS005G010082E2LogY ^ 2) 4 2 = q11EdgeS005G010082E2LogH4 := by
  have hBridge1 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge8 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogH4 = N3.frac (63209277776553653577458420) (565902736542665773093557099) := by simp only [q11EdgeS005G010082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62878081838073974788173011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36799548719964309920601 : Int) * (1 : Int) * (62878081838073974788173011 : Int) = (36799548719964309920601 : Int) * 5716189258006724980743001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH5) = N3.frac (36799548719964309920601) (62878081838073974788173011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62878081838073974788173011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (565902736542665773093557099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62878081838073974788173011 + (36799548719964309920601 : Int) * 9) * (565902736542665773093557099 : Int) = (63209277776553653577458420 : Int) * 9 * 62878081838073974788173011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH5)) = N3.frac (63209277776553653577458420) (565902736542665773093557099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (565902736542665773093557099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (565902736542665773093557099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63209277776553653577458420 : Int) * 565902736542665773093557099 = (63209277776553653577458420 : Int) * 565902736542665773093557099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH5)) = q11EdgeS005G010082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 4 1 q11EdgeS005G010082E2LogH5 q11EdgeS005G010082E2LogH4 q11EdgeS005G010082E2LogH5_exact hBridge32
theorem q11EdgeS005G010082E2LogH3_exact : hsum (q11EdgeS005G010082E2LogY ^ 2) 3 3 = q11EdgeS005G010082E2LogH3 := by
  have hBridge1 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge8 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogH3 = N3.frac (51604597682245081593300684243802074274191652229953) (359423015966866203983035279326457607077102115346011) := by simp only [q11EdgeS005G010082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E2LogH4 = N3.frac (63209277776553653577458420) (565902736542665773093557099) := by simp only [q11EdgeS005G010082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (565902736542665773093557099 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (359423015966866203983035279326457607077102115346011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36799548719964309920601 : Int) * (63209277776553653577458420 : Int) * (359423015966866203983035279326457607077102115346011 : Int) = (258452544121338167152787197165273263177064323380 : Int) * 5716189258006724980743001 * 565902736542665773093557099 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH4) = N3.frac (258452544121338167152787197165273263177064323380) (359423015966866203983035279326457607077102115346011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (359423015966866203983035279326457607077102115346011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (359423015966866203983035279326457607077102115346011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 359423015966866203983035279326457607077102115346011 + (258452544121338167152787197165273263177064323380 : Int) * 7) * (359423015966866203983035279326457607077102115346011 : Int) = (51604597682245081593300684243802074274191652229953 : Int) * 7 * 359423015966866203983035279326457607077102115346011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH4)) = N3.frac (51604597682245081593300684243802074274191652229953) (359423015966866203983035279326457607077102115346011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359423015966866203983035279326457607077102115346011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (359423015966866203983035279326457607077102115346011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51604597682245081593300684243802074274191652229953 : Int) * 359423015966866203983035279326457607077102115346011 = (51604597682245081593300684243802074274191652229953 : Int) * 359423015966866203983035279326457607077102115346011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH4)) = q11EdgeS005G010082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 3 2 q11EdgeS005G010082E2LogH4 q11EdgeS005G010082E2LogH3 q11EdgeS005G010082E2LogH4_exact hBridge32
theorem q11EdgeS005G010082E2LogH2_exact : hsum (q11EdgeS005G010082E2LogY ^ 2) 2 4 = q11EdgeS005G010082E2LogH2 := by
  have hBridge1 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge8 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogH2 = N3.frac (2064025112483089867926453648977308281062095086065968556406619215769101327776) (10272649914750900959960157970458929188924399629816118650246957829294907595055) := by simp only [q11EdgeS005G010082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E2LogH3 = N3.frac (51604597682245081593300684243802074274191652229953) (359423015966866203983035279326457607077102115346011) := by simp only [q11EdgeS005G010082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (359423015966866203983035279326457607077102115346011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2054529982950180191992031594091785837784879925963223730049391565858981519011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36799548719964309920601 : Int) * (51604597682245081593300684243802074274191652229953 : Int) * (2054529982950180191992031594091785837784879925963223730049391565858981519011 : Int) = (1899025906581935186884410977104488655443032020548965271445529982023961753 : Int) * 5716189258006724980743001 * 359423015966866203983035279326457607077102115346011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH3) = N3.frac (1899025906581935186884410977104488655443032020548965271445529982023961753) (2054529982950180191992031594091785837784879925963223730049391565858981519011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2054529982950180191992031594091785837784879925963223730049391565858981519011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10272649914750900959960157970458929188924399629816118650246957829294907595055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2054529982950180191992031594091785837784879925963223730049391565858981519011 + (1899025906581935186884410977104488655443032020548965271445529982023961753 : Int) * 5) * (10272649914750900959960157970458929188924399629816118650246957829294907595055 : Int) = (2064025112483089867926453648977308281062095086065968556406619215769101327776 : Int) * 5 * 2054529982950180191992031594091785837784879925963223730049391565858981519011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH3)) = N3.frac (2064025112483089867926453648977308281062095086065968556406619215769101327776) (10272649914750900959960157970458929188924399629816118650246957829294907595055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10272649914750900959960157970458929188924399629816118650246957829294907595055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10272649914750900959960157970458929188924399629816118650246957829294907595055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2064025112483089867926453648977308281062095086065968556406619215769101327776 : Int) * 10272649914750900959960157970458929188924399629816118650246957829294907595055 = (2064025112483089867926453648977308281062095086065968556406619215769101327776 : Int) * 10272649914750900959960157970458929188924399629816118650246957829294907595055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH3)) = q11EdgeS005G010082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 2 3 q11EdgeS005G010082E2LogH3 q11EdgeS005G010082E2LogH2 q11EdgeS005G010082E2LogH3_exact hBridge32
theorem q11EdgeS005G010082E2LogH1_exact : hsum (q11EdgeS005G010082E2LogY ^ 2) 1 5 = q11EdgeS005G010082E2LogH1 := by
  have hBridge1 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge8 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogH1 = N3.frac (58948276672020953027654689307114752647339378544051731989049065451362652009467505429714981006641200183) (176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165) := by simp only [q11EdgeS005G010082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E2LogH2 = N3.frac (2064025112483089867926453648977308281062095086065968556406619215769101327776) (10272649914750900959960157970458929188924399629816118650246957829294907595055) := by simp only [q11EdgeS005G010082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10272649914750900959960157970458929188924399629816118650246957829294907595055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58720411093962799186002433771967959387211839959879961599117658041948092268670996500992538611933460055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36799548719964309920601 : Int) * (2064025112483089867926453648977308281062095086065968556406619215769101327776 : Int) * (58720411093962799186002433771967959387211839959879961599117658041948092268670996500992538611933460055 : Int) = (75955192686051280550751845048931086709179528057256796643802469804853246932169642907480798235913376 : Int) * 5716189258006724980743001 * 10272649914750900959960157970458929188924399629816118650246957829294907595055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH2) = N3.frac (75955192686051280550751845048931086709179528057256796643802469804853246932169642907480798235913376) (58720411093962799186002433771967959387211839959879961599117658041948092268670996500992538611933460055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58720411093962799186002433771967959387211839959879961599117658041948092268670996500992538611933460055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58720411093962799186002433771967959387211839959879961599117658041948092268670996500992538611933460055 + (75955192686051280550751845048931086709179528057256796643802469804853246932169642907480798235913376 : Int) * 3) * (176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165 : Int) = (58948276672020953027654689307114752647339378544051731989049065451362652009467505429714981006641200183 : Int) * 3 * 58720411093962799186002433771967959387211839959879961599117658041948092268670996500992538611933460055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH2)) = N3.frac (58948276672020953027654689307114752647339378544051731989049065451362652009467505429714981006641200183) (176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (58948276672020953027654689307114752647339378544051731989049065451362652009467505429714981006641200183 : Int) * 176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165 = (58948276672020953027654689307114752647339378544051731989049065451362652009467505429714981006641200183 : Int) * 176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH2)) = q11EdgeS005G010082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 1 4 q11EdgeS005G010082E2LogH2 q11EdgeS005G010082E2LogH1 q11EdgeS005G010082E2LogH2_exact hBridge32
theorem q11EdgeS005G010082E2LogH0_exact : hsum (q11EdgeS005G010082E2LogY ^ 2) 0 6 = q11EdgeS005G010082E2LogH0 := by
  have hBridge1 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge8 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E2LogH0 = N3.frac (336380073114165731876841975197407768620218181810703020664368389379424616060410405754997810425814762350180698189532234679881716) (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055) := by simp only [q11EdgeS005G010082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E2LogH1 = N3.frac (58948276672020953027654689307114752647339378544051731989049065451362652009467505429714981006641200183) (176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165) := by simp only [q11EdgeS005G010082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36799548719964309920601 : Int) * (58948276672020953027654689307114752647339378544051731989049065451362652009467505429714981006641200183 : Int) * (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 : Int) = (723089993116656884375717199732761245790796279096255529888352355738012024555446495498233292366423499469171538126388025556661 : Int) * 5716189258006724980743001 * 176161233281888397558007301315903878161635519879639884797352974125844276806012989502977615835800380165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH1) = N3.frac (723089993116656884375717199732761245790796279096255529888352355738012024555446495498233292366423499469171538126388025556661) (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 + (723089993116656884375717199732761245790796279096255529888352355738012024555446495498233292366423499469171538126388025556661 : Int) * 1) * (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 : Int) = (336380073114165731876841975197407768620218181810703020664368389379424616060410405754997810425814762350180698189532234679881716 : Int) * 1 * 335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH1)) = N3.frac (336380073114165731876841975197407768620218181810703020664368389379424616060410405754997810425814762350180698189532234679881716) (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (336380073114165731876841975197407768620218181810703020664368389379424616060410405754997810425814762350180698189532234679881716 : Int) * 335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 = (336380073114165731876841975197407768620218181810703020664368389379424616060410405754997810425814762350180698189532234679881716 : Int) * 335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082E2LogY ^ 2) * q11EdgeS005G010082E2LogH1)) = q11EdgeS005G010082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 0 5 q11EdgeS005G010082E2LogH1 q11EdgeS005G010082E2LogH0 q11EdgeS005G010082E2LogH1_exact hBridge32
theorem q11EdgeS005G010082E2LogP0_exact : (q11EdgeS005G010082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082E2LogP0 := by
  have hBridge1 : q11EdgeS005G010082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082E2LogP1_exact : (q11EdgeS005G010082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082E2LogP1 := by
  have hBridge1 : q11EdgeS005G010082E2LogP1 = N3.frac (36799548719964309920601) (5716189258006724980743001) := by simp only [q11EdgeS005G010082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge10 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (36799548719964309920601 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 1 * 5716189258006724980743001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E2LogP0 * (q11EdgeS005G010082E2LogY ^ 2)) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36799548719964309920601 : Int) * 5716189258006724980743001 = (36799548719964309920601 : Int) * 5716189258006724980743001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E2LogP0 * (q11EdgeS005G010082E2LogY ^ 2)) = q11EdgeS005G010082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 0 q11EdgeS005G010082E2LogP0 q11EdgeS005G010082E2LogP1 q11EdgeS005G010082E2LogP0_exact hBridge19
theorem q11EdgeS005G010082E2LogP2_exact : (q11EdgeS005G010082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082E2LogP2 := by
  have hBridge1 : q11EdgeS005G010082E2LogP2 = N3.frac (1354206785993026880768672936143207506924201201) (32674819633351473089366843575132509734282010486001) := by simp only [q11EdgeS005G010082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E2LogP1 = N3.frac (36799548719964309920601) (5716189258006724980743001) := by simp only [q11EdgeS005G010082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge10 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge9.trans hBridge8
  have hInt11 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32674819633351473089366843575132509734282010486001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36799548719964309920601 : Int) * (36799548719964309920601 : Int) * (32674819633351473089366843575132509734282010486001 : Int) = (1354206785993026880768672936143207506924201201 : Int) * 5716189258006724980743001 * 5716189258006724980743001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E2LogP1 * (q11EdgeS005G010082E2LogY ^ 2)) = N3.frac (1354206785993026880768672936143207506924201201) (32674819633351473089366843575132509734282010486001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32674819633351473089366843575132509734282010486001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32674819633351473089366843575132509734282010486001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1354206785993026880768672936143207506924201201 : Int) * 32674819633351473089366843575132509734282010486001 = (1354206785993026880768672936143207506924201201 : Int) * 32674819633351473089366843575132509734282010486001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E2LogP1 * (q11EdgeS005G010082E2LogY ^ 2)) = q11EdgeS005G010082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 1 q11EdgeS005G010082E2LogP1 q11EdgeS005G010082E2LogP2 q11EdgeS005G010082E2LogP1_exact hBridge19
theorem q11EdgeS005G010082E2LogP3_exact : (q11EdgeS005G010082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082E2LogP3 := by
  have hBridge1 : q11EdgeS005G010082E2LogP3 = N3.frac (49834198598056674531401655032912438304884065910525355136861658841801) (186775452995470926544730144917435076162261811451202157277217415078089229001) := by simp only [q11EdgeS005G010082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E2LogP2 = N3.frac (1354206785993026880768672936143207506924201201) (32674819633351473089366843575132509734282010486001) := by simp only [q11EdgeS005G010082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge10 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge9.trans hBridge8
  have hInt11 : (32674819633351473089366843575132509734282010486001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186775452995470926544730144917435076162261811451202157277217415078089229001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1354206785993026880768672936143207506924201201 : Int) * (36799548719964309920601 : Int) * (186775452995470926544730144917435076162261811451202157277217415078089229001 : Int) = (49834198598056674531401655032912438304884065910525355136861658841801 : Int) * 32674819633351473089366843575132509734282010486001 * 5716189258006724980743001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E2LogP2 * (q11EdgeS005G010082E2LogY ^ 2)) = N3.frac (49834198598056674531401655032912438304884065910525355136861658841801) (186775452995470926544730144917435076162261811451202157277217415078089229001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186775452995470926544730144917435076162261811451202157277217415078089229001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (186775452995470926544730144917435076162261811451202157277217415078089229001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49834198598056674531401655032912438304884065910525355136861658841801 : Int) * 186775452995470926544730144917435076162261811451202157277217415078089229001 = (49834198598056674531401655032912438304884065910525355136861658841801 : Int) * 186775452995470926544730144917435076162261811451202157277217415078089229001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E2LogP2 * (q11EdgeS005G010082E2LogY ^ 2)) = q11EdgeS005G010082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 2 q11EdgeS005G010082E2LogP2 q11EdgeS005G010082E2LogP3 q11EdgeS005G010082E2LogP2_exact hBridge19
theorem q11EdgeS005G010082E2LogP4_exact : (q11EdgeS005G010082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082E2LogP4 := by
  have hBridge1 : q11EdgeS005G010082E2LogP4 = N3.frac (1833876019229563705234748197071166850707690744544752965872406283294237406928977271929842401) (1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001) := by simp only [q11EdgeS005G010082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E2LogP3 = N3.frac (49834198598056674531401655032912438304884065910525355136861658841801) (186775452995470926544730144917435076162261811451202157277217415078089229001) := by simp only [q11EdgeS005G010082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge10 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge9.trans hBridge8
  have hInt11 : (186775452995470926544730144917435076162261811451202157277217415078089229001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49834198598056674531401655032912438304884065910525355136861658841801 : Int) * (36799548719964309920601 : Int) * (1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001 : Int) = (1833876019229563705234748197071166850707690744544752965872406283294237406928977271929842401 : Int) * 186775452995470926544730144917435076162261811451202157277217415078089229001 * 5716189258006724980743001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E2LogP3 * (q11EdgeS005G010082E2LogY ^ 2)) = N3.frac (1833876019229563705234748197071166850707690744544752965872406283294237406928977271929842401) (1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1833876019229563705234748197071166850707690744544752965872406283294237406928977271929842401 : Int) * 1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001 = (1833876019229563705234748197071166850707690744544752965872406283294237406928977271929842401 : Int) * 1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E2LogP3 * (q11EdgeS005G010082E2LogY ^ 2)) = q11EdgeS005G010082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 3 q11EdgeS005G010082E2LogP3 q11EdgeS005G010082E2LogP4 q11EdgeS005G010082E2LogP3_exact hBridge19
theorem q11EdgeS005G010082E2LogP5_exact : (q11EdgeS005G010082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082E2LogP5 := by
  have hBridge1 : q11EdgeS005G010082E2LogP5 = N3.frac (67485809916012535254395610135604609034779389988412376725973372666259584633975406877822472785932234230750753203001) (6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001) := by simp only [q11EdgeS005G010082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E2LogP4 = N3.frac (1833876019229563705234748197071166850707690744544752965872406283294237406928977271929842401) (1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001) := by simp only [q11EdgeS005G010082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge10 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge9.trans hBridge8
  have hInt11 : (1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1833876019229563705234748197071166850707690744544752965872406283294237406928977271929842401 : Int) * (36799548719964309920601 : Int) * (6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001 : Int) = (67485809916012535254395610135604609034779389988412376725973372666259584633975406877822472785932234230750753203001 : Int) * 1067643838072050894290953341308508352494760726543272029074866509853601677612199936381682520216972001 * 5716189258006724980743001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E2LogP4 * (q11EdgeS005G010082E2LogY ^ 2)) = N3.frac (67485809916012535254395610135604609034779389988412376725973372666259584633975406877822472785932234230750753203001) (6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67485809916012535254395610135604609034779389988412376725973372666259584633975406877822472785932234230750753203001 : Int) * 6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001 = (67485809916012535254395610135604609034779389988412376725973372666259584633975406877822472785932234230750753203001 : Int) * 6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E2LogP4 * (q11EdgeS005G010082E2LogY ^ 2)) = q11EdgeS005G010082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 4 q11EdgeS005G010082E2LogP4 q11EdgeS005G010082E2LogP5 q11EdgeS005G010082E2LogP4_exact hBridge19
theorem q11EdgeS005G010082E2LogP6_exact : (q11EdgeS005G010082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082E2LogP6 := by
  have hBridge1 : q11EdgeS005G010082E2LogP6 = N3.frac (2483447349910553825310640540434598950842419558677139863597315993439431595568922731778319832172304569447007626500602389639525840744923601) (34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001) := by simp only [q11EdgeS005G010082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E2LogP5 = N3.frac (67485809916012535254395610135604609034779389988412376725973372666259584633975406877822472785932234230750753203001) (6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001) := by simp only [q11EdgeS005G010082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge10 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge9.trans hBridge8
  have hInt11 : (6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67485809916012535254395610135604609034779389988412376725973372666259584633975406877822472785932234230750753203001 : Int) * (36799548719964309920601 : Int) * (34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001 : Int) = (2483447349910553825310640540434598950842419558677139863597315993439431595568922731778319832172304569447007626500602389639525840744923601 : Int) * 6102854238564528636226659236321363770444134282392850275172364309521574618833726531990901402426333433649300484571015393715001 * 5716189258006724980743001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E2LogP5 * (q11EdgeS005G010082E2LogY ^ 2)) = N3.frac (2483447349910553825310640540434598950842419558677139863597315993439431595568922731778319832172304569447007626500602389639525840744923601) (34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2483447349910553825310640540434598950842419558677139863597315993439431595568922731778319832172304569447007626500602389639525840744923601 : Int) * 34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001 = (2483447349910553825310640540434598950842419558677139863597315993439431595568922731778319832172304569447007626500602389639525840744923601 : Int) * 34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E2LogP5 * (q11EdgeS005G010082E2LogY ^ 2)) = q11EdgeS005G010082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2LogY ^ 2) 5 q11EdgeS005G010082E2LogP5 q11EdgeS005G010082E2LogP6 q11EdgeS005G010082E2LogP5_exact hBridge19
def q11EdgeS005G010082E2LogPositive : QI := ⟨((938943774217 : Rat) / 1099511627776), ((938943774219 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082E2LogPositive_exact : logPos q11EdgeS005G010082E2LogArgument q11EdgeS005G010082E2LogK = q11EdgeS005G010082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082E2LogArgument q11EdgeS005G010082E2LogK q11EdgeS005G010082E2LogDown q11EdgeS005G010082E2LogUp q11EdgeS005G010082E2LogY q11EdgeS005G010082E2LogH0 q11EdgeS005G010082E2LogP6 q11EdgeS005G010082E2LogPositive
    q11EdgeS005G010082E2LogDown_exact q11EdgeS005G010082E2LogUp_exact q11EdgeS005G010082E2LogY_exact q11EdgeS005G010082E2LogH0_exact q11EdgeS005G010082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E2LogDown = N3.frac (1291343712475) (1099511627776) := by simp only [q11EdgeS005G010082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082E2LogUp = N3.frac (322835928119) (274877906944) := by simp only [q11EdgeS005G010082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082E2LogY = N3.frac (191832084699) (2390855340251) := by simp only [q11EdgeS005G010082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082E2LogH0 = N3.frac (336380073114165731876841975197407768620218181810703020664368389379424616060410405754997810425814762350180698189532234679881716) (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055) := by simp only [q11EdgeS005G010082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082E2LogP6 = N3.frac (2483447349910553825310640540434598950842419558677139863597315993439431595568922731778319832172304569447007626500602389639525840744923601) (34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001) := by simp only [q11EdgeS005G010082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1291343712475 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2390855340251 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2390855340251 ≤ (191832084699 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G010082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (191832084699 : Int) * (336380073114165731876841975197407768620218181810703020664368389379424616060410405754997810425814762350180698189532234679881716 : Int) * (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 : Int) = (64528490676692453374121674022707584315194288616970563044822264122771994995986204657493697012164442747244419993049303598301814495013463484 : Int) * 2390855340251 * 335656983121049074992466257997675007374427385531606765134480037023686604035854959259499577133448338850711526651405846654325055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0) = N3.frac (64528490676692453374121674022707584315194288616970563044822264122771994995986204657493697012164442747244419993049303598301814495013463484) (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (64528490676692453374121674022707584315194288616970563044822264122771994995986204657493697012164442747244419993049303598301814495013463484 : Int) * (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 : Int) = (129056981353384906748243348045415168630388577233941126089644528245543989991972409314987394024328885494488839986098607196603628990026926968 : Int) * 1 * 802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) = N3.frac (129056981353384906748243348045415168630388577233941126089644528245543989991972409314987394024328885494488839986098607196603628990026926968) (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (83405155525969973999570759246376222170581015680390200464097275495021959500033704592740381425622541573981440701782615651874793911870629601688697375778222059298251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (191832084699 : Int) * (2483447349910553825310640540434598950842419558677139863597315993439431595568922731778319832172304569447007626500602389639525840744923601 : Int) * (83405155525969973999570759246376222170581015680390200464097275495021959500033704592740381425622541573981440701782615651874793911870629601688697375778222059298251 : Int) = (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099 : Int) * 2390855340251 * 34885069841663369507463907665782397920599258758298520275912781450745510749260380343494987847907728128861447945837823972013923726098432515970619458001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) = N3.frac (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099) (83405155525969973999570759246376222170581015680390200464097275495021959500033704592740381425622541573981440701782615651874793911870629601688697375778222059298251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2390855340251 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (191832084699 : Int) * (191832084699 : Int) * (5716189258006724980743001 : Int) = (36799548719964309920601 : Int) * 2390855340251 * 2390855340251 := by decide +kernel
  have hBridge36 : (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) = N3.frac (36799548719964309920601) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G010082E2LogY ^ 2) = (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogY) := pow_two q11EdgeS005G010082E2LogY
  have hBridge38 : (q11EdgeS005G010082E2LogY ^ 2) = N3.frac (36799548719964309920601) (5716189258006724980743001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5716189258006724980743001 - (36799548719964309920601 : Int) * 1) * (5716189258006724980743001 : Int) = (5679389709286760670822400 : Int) * 1 * 5716189258006724980743001 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2)) = N3.frac (5679389709286760670822400) (5716189258006724980743001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (83405155525969973999570759246376222170581015680390200464097275495021959500033704592740381425622541573981440701782615651874793911870629601688697375778222059298251 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5716189258006724980743001 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (82868211778004496539785401841454155719595168139929135777306610532940157738201061557754501925423065531326751088418834696084325959349346074634094046846745208422400 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5679389709286760670822400 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099 : Int) * 5716189258006724980743001 * (82868211778004496539785401841454155719595168139929135777306610532940157738201061557754501925423065531326751088418834696084325959349346074634094046846745208422400 : Int) = (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099 : Int) * 83405155525969973999570759246376222170581015680390200464097275495021959500033704592740381425622541573981440701782615651874793911870629601688697375778222059298251 * (5679389709286760670822400 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))) = N3.frac (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099) (82868211778004496539785401841454155719595168139929135777306610532940157738201061557754501925423065531326751088418834696084325959349346074634094046846745208422400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (82868211778004496539785401841454155719595168139929135777306610532940157738201061557754501925423065531326751088418834696084325959349346074634094046846745208422400 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099 : Int) * (41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200 : Int) = (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099 : Int) * 1 * 82868211778004496539785401841454155719595168139929135777306610532940157738201061557754501925423065531326751088418834696084325959349346074634094046846745208422400 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2)))) = N3.frac (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099) (41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G010082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G010082E2LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G010082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((322835928119 : Int) * 1099511627776 - (1291343712475 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G010082E2LogUp - q11EdgeS005G010082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1291343712475 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1291343712475 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1291343712475 : Int) = (1 : Int) * 1099511627776 * (1291343712475 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G010082E2LogUp - q11EdgeS005G010082E2LogDown) / q11EdgeS005G010082E2LogDown) = N3.frac (1) (1291343712475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((129056981353384906748243348045415168630388577233941126089644528245543989991972409314987394024328885494488839986098607196603628990026926968 : Int) * 41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200 - (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099 : Int) * 802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805) * (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) = (73296489180997519371204745847920969565315503858753667152270176795869853528572379374846338979973648811947238359327100912382215365174114194172454395813994852956231 : Int) * 802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 * 41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) = N3.frac (73296489180997519371204745847920969565315503858753667152270176795869853528572379374846338979973648811947238359327100912382215365174114194172454395813994852956231) (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G010082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((73296489180997519371204745847920969565315503858753667152270176795869853528572379374846338979973648811947238359327100912382215365174114194172454395813994852956231 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200) * (8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 : Int) = (7423701469742259988008040604884930755271452917589413668271901633059635660278701883403545406008113309514478256343744121838434212032266660247209771019499933248365514041479798763 : Int) * 455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) + ((q11EdgeS005G010082E2LogK : Rat) * L2.lo)) = N3.frac (7423701469742259988008040604884930755271452917589413668271901633059635660278701883403545406008113309514478256343744121838434212032266660247209771019499933248365514041479798763) (8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((129056981353384906748243348045415168630388577233941126089644528245543989991972409314987394024328885494488839986098607196603628990026926968 : Int) * 41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200 + (476404882373548451490989246138593120208099566182247294708669628482540370167594298574685108937188995328183094598962514583851321159979369481316081099 : Int) * 802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805) * (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) = (73296489181008000278616963913853771328730552907398245342726186236353444260398995262990026054542291884343856517224320940463392540494958923237973941942583806740409 : Int) * 802507290587499950111181730526668029723105520991462046970330712690233313038534718424056604491381247415848649345594580170217059352779288805 * 41434105889002248269892700920727077859797584069964567888653305266470078869100530778877250962711532765663375544209417348042162979674673037317047023423372604211200 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) = N3.frac (73296489181008000278616963913853771328730552907398245342726186236353444260398995262990026054542291884343856517224320940463392540494958923237973941942583806740409) (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1291343712475 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((73296489181008000278616963913853771328730552907398245342726186236353444260398995262990026054542291884343856517224320940463392540494958923237973941942583806740409 : Int) * 1291343712475 + (1 : Int) * 455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200) * (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) = (73296489181360946717567351719255797015414684649453617543503440225418433576833829107020514323689621602200449328387841397272362834101966399271661286288041872279481 : Int) * 455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 * 1291343712475 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) + ((q11EdgeS005G010082E2LogUp - q11EdgeS005G010082E2LogDown) / q11EdgeS005G010082E2LogDown)) = N3.frac (73296489181360946717567351719255797015414684649453617543503440225418433576833829107020514323689621602200449328387841397272362834101966399271661286288041872279481) (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G010082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((73296489181360946717567351719255797015414684649453617543503440225418433576833829107020514323689621602200449328387841397272362834101966399271661286288041872279481 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200) * (8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 : Int) = (7423701469749191814538847738294695086727980637102886191917131675599579170239575221914160682559857362951155440060528929907900699915150796369487425347855120144379489514076102677 : Int) * 455775164779024730968819710127997856457773424769610246775186357931170867560105838567649760589826860422297130986303590828463792776421403410487517257657098646323200 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) + ((q11EdgeS005G010082E2LogUp - q11EdgeS005G010082E2LogDown) / q11EdgeS005G010082E2LogDown)) + ((q11EdgeS005G010082E2LogK : Rat) * L2.hi)) = N3.frac (7423701469749191814538847738294695086727980637102886191917131675599579170239575221914160682559857362951155440060528929907900699915150796369487425347855120144379489514076102677) (8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (938943774217 : Int) * 8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 ≤ (7423701469742259988008040604884930755271452917589413668271901633059635660278701883403545406008113309514478256343744121838434212032266660247209771019499933248365514041479798763 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (7423701469742259988008040604884930755271452917589413668271901633059635660278701883403545406008113309514478256343744121838434212032266660247209771019499933248365514041479798763 : Int) * 1099511627776 < ((938943774217 : Int)+1) * 8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) + ((q11EdgeS005G010082E2LogK : Rat) * L2.lo))) = N3.frac (938943774217) 1099511627776 := root129_rdn_cert (938943774217 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((938943774219 : Int)-1) * 8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 < (7423701469749191814538847738294695086727980637102886191917131675599579170239575221914160682559857362951155440060528929907900699915150796369487425347855120144379489514076102677 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (7423701469749191814538847738294695086727980637102886191917131675599579170239575221914160682559857362951155440060528929907900699915150796369487425347855120144379489514076102677 : Int) * 1099511627776 ≤ (938943774219 : Int) * 8693221374111647242905039026794392708926647658722119269851424368499200202180973788598056041523492058225576991773673836297298293617656772813558907654897664000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) + ((q11EdgeS005G010082E2LogUp - q11EdgeS005G010082E2LogDown) / q11EdgeS005G010082E2LogDown)) + ((q11EdgeS005G010082E2LogK : Rat) * L2.hi))) = N3.frac (938943774219) 1099511627776 := root129_rup_cert (938943774219 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G010082E2LogPositive.lo = N3.frac (938943774217) (1099511627776) := by simp only [q11EdgeS005G010082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G010082E2LogPositive.hi = N3.frac (938943774219) (1099511627776) := by simp only [q11EdgeS005G010082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (938943774217 : Int) * 1099511627776 = (938943774217 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) + ((q11EdgeS005G010082E2LogK : Rat) * L2.lo))) = q11EdgeS005G010082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (938943774219 : Int) * 1099511627776 = (938943774219 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E2LogY * q11EdgeS005G010082E2LogP6) / ((1 : Rat) - (q11EdgeS005G010082E2LogY ^ 2))))) + ((q11EdgeS005G010082E2LogUp - q11EdgeS005G010082E2LogDown) / q11EdgeS005G010082E2LogDown)) + ((q11EdgeS005G010082E2LogK : Rat) * L2.hi))) = q11EdgeS005G010082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G010082E2LogValue : QI := ⟨((938943774217 : Rat) / 1099511627776), ((938943774219 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082E2LogValue_exact : logI q11EdgeS005G010082E2LogArgument = q11EdgeS005G010082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082E2LogArgument q11EdgeS005G010082E2LogK q11EdgeS005G010082E2LogPositive q11EdgeS005G010082E2LogValue q11EdgeS005G010082E2LogK_exact q11EdgeS005G010082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E2LogArgument = N3.frac (304992638810500043675796438976585501977940961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (304992638810500043675796438976585501977940961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082E2LogPositive.lo = N3.frac (938943774217) (1099511627776) := by simp only [q11EdgeS005G010082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082E2LogPositive.hi = N3.frac (938943774219) (1099511627776) := by simp only [q11EdgeS005G010082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082E2LogValue.lo = N3.frac (938943774217) (1099511627776) := by simp only [q11EdgeS005G010082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082E2LogValue.hi = N3.frac (938943774219) (1099511627776) := by simp only [q11EdgeS005G010082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (938943774217 : Int) * 1099511627776 = (938943774217 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082E2LogPositive.lo = q11EdgeS005G010082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (938943774219 : Int) * 1099511627776 = (938943774219 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082E2LogPositive.hi = q11EdgeS005G010082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082E2AtanMagnitude : Rat := ((11718209599644933848719 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082E2AtanReduced : Rat := ((11718209599644933848719 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082E2AtanRatio : Rat := ((8025884550129735394876 : Rat) / 86950567263534801546157)
def q11EdgeS005G010082E2AtanDown : Rat := ((101489313569 : Rat) / 1099511627776)
def q11EdgeS005G010082E2AtanUp : Rat := ((50744656785 : Rat) / 549755813888)
def q11EdgeS005G010082E2AtanIndex : Nat := 3
theorem q11EdgeS005G010082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082E2AtanArgument = q11EdgeS005G010082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082E2AtanArgument = N3.frac (-11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-11718209599644933848719 : Int) * 1 < (0 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G010082E2AtanArgument) = N3.frac (11718209599644933848719) (12948984616150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-11718209599644933848719) (12948984616150000000000))
  have hBridge8 : q11EdgeS005G010082E2AtanMagnitude = N3.frac (11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11718209599644933848719 : Int) * 12948984616150000000000 = (11718209599644933848719 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G010082E2AtanArgument) = q11EdgeS005G010082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G010082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082E2AtanMagnitude = q11EdgeS005G010082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G010082E2AtanMagnitude = N3.frac (11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (11718209599644933848719 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082E2AtanReduced = N3.frac (11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11718209599644933848719 : Int) * 12948984616150000000000 = (11718209599644933848719 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082E2AtanMagnitude = q11EdgeS005G010082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082E2AtanIndex_exact : atIdx q11EdgeS005G010082E2AtanReduced = q11EdgeS005G010082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G010082E2AtanReduced = N3.frac (11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 12948984616150000000000 ≤ (11718209599644933848719 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 12948984616150000000000 ≤ (11718209599644933848719 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 12948984616150000000000 ≤ (11718209599644933848719 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G010082E2AtanIndex]
theorem q11EdgeS005G010082E2AtanRatio_exact : (q11EdgeS005G010082E2AtanReduced - (q11EdgeS005G010082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082E2AtanReduced * ((q11EdgeS005G010082E2AtanIndex : Rat) / 4)) = q11EdgeS005G010082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G010082E2AtanReduced = N3.frac (11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G010082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G010082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G010082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((11718209599644933848719 : Int) * 4 - (3 : Int) * 12948984616150000000000) * (12948984616150000000000 : Int) = (2006471137532433848719 : Int) * 12948984616150000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082E2AtanReduced - ((q11EdgeS005G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2006471137532433848719) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11718209599644933848719 : Int) * (3 : Int) * (51795938464600000000000 : Int) = (35154628798934801546157 : Int) * 12948984616150000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082E2AtanReduced * ((q11EdgeS005G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (35154628798934801546157) (51795938464600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 51795938464600000000000 + (35154628798934801546157 : Int) * 1) * (51795938464600000000000 : Int) = (86950567263534801546157 : Int) * 1 * 51795938464600000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082E2AtanReduced * ((q11EdgeS005G010082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (86950567263534801546157) (51795938464600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86950567263534801546157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (86950567263534801546157 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2006471137532433848719 : Int) * 51795938464600000000000 * (86950567263534801546157 : Int) = (8025884550129735394876 : Int) * 12948984616150000000000 * (86950567263534801546157 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082E2AtanReduced - ((q11EdgeS005G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082E2AtanReduced * ((q11EdgeS005G010082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8025884550129735394876) (86950567263534801546157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082E2AtanRatio = N3.frac (8025884550129735394876) (86950567263534801546157) := by simp only [q11EdgeS005G010082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (86950567263534801546157 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (86950567263534801546157 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (8025884550129735394876 : Int) * 86950567263534801546157 = (8025884550129735394876 : Int) * 86950567263534801546157 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082E2AtanReduced - ((q11EdgeS005G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082E2AtanReduced * ((q11EdgeS005G010082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082E2AtanDown_exact : rdn q11EdgeS005G010082E2AtanRatio = q11EdgeS005G010082E2AtanDown := by
  have hBridge1 : q11EdgeS005G010082E2AtanRatio = N3.frac (8025884550129735394876) (86950567263534801546157) := by simp only [q11EdgeS005G010082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (86950567263534801546157 : Nat) := by decide +kernel
  have hInt3 : (101489313569 : Int) * 86950567263534801546157 ≤ (8025884550129735394876 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8025884550129735394876 : Int) * 1099511627776 < ((101489313569 : Int)+1) * 86950567263534801546157 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082E2AtanRatio) = N3.frac (101489313569) 1099511627776 := root129_rdn_cert (101489313569 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (101489313569 : Int) * 1099511627776 = (101489313569 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082E2AtanRatio) = q11EdgeS005G010082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082E2AtanUp_exact : rup q11EdgeS005G010082E2AtanRatio = q11EdgeS005G010082E2AtanUp := by
  have hBridge1 : q11EdgeS005G010082E2AtanRatio = N3.frac (8025884550129735394876) (86950567263534801546157) := by simp only [q11EdgeS005G010082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (86950567263534801546157 : Nat) := by decide +kernel
  have hInt3 : ((101489313570 : Int)-1) * 86950567263534801546157 < (8025884550129735394876 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8025884550129735394876 : Int) * 1099511627776 ≤ (101489313570 : Int) * 86950567263534801546157 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082E2AtanRatio) = N3.frac (101489313570) 1099511627776 := root129_rup_cert (101489313570 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082E2AtanUp = N3.frac (50744656785) (549755813888) := by simp only [q11EdgeS005G010082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (101489313570 : Int) * 549755813888 = (50744656785 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082E2AtanRatio) = q11EdgeS005G010082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082E2AtanH0 : Rat := ((1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G010082E2AtanH1 : Rat := ((350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G010082E2AtanH2 : Rat := ((173860360867313761203253371088559591232555835978475031827613089288097607699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G010082E2AtanH3 : Rat := ((143736539284505184294403050131967247307905258122175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G010082E2AtanH4 : Rat := ((13205483288842559654108087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G010082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082E2AtanP1 : Rat := ((10300080768706807517761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G010082E2AtanP2 : Rat := ((106091663841883818865235365908059466330453121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G010082E2AtanP3 : Rat := ((1092752706457894901159422714981334518105149799479082853816385382081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G010082E2AtanP4 : Rat := ((11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G010082E2AtanP5 : Rat := ((115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G010082E2AtanP6 : Rat := ((1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G010082E2AtanH6_exact : hsum (-q11EdgeS005G010082E2AtanDown ^ 2) 6 0 = q11EdgeS005G010082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge8 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (-10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082E2AtanH5_exact : hsum (-q11EdgeS005G010082E2AtanDown ^ 2) 5 1 = q11EdgeS005G010082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge8 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (-10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10300080768706807517761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH6)) = q11EdgeS005G010082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E2AtanDown ^ 2) 5 0 q11EdgeS005G010082E2AtanH6 q11EdgeS005G010082E2AtanH5 q11EdgeS005G010082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1a42fc14b3d606b9 : q11EdgeS005G010082E2AtanH4 = N3.frac (13205483288842559654108087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanH4_exact : hsum (-q11EdgeS005G010082E2AtanDown ^ 2) 4 2 = q11EdgeS005G010082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge8 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (-10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E2AtanH4 = N3.frac (13205483288842559654108087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a42fc14b3d606b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10300080768706807517761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10300080768706807517761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH5) = N3.frac (-10300080768706807517761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10300080768706807517761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205483288842559654108087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH5)) = N3.frac (13205483288842559654108087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205483288842559654108087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205483288842559654108087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH5)) = q11EdgeS005G010082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E2AtanDown ^ 2) 4 1 q11EdgeS005G010082E2AtanH5 q11EdgeS005G010082E2AtanH4 q11EdgeS005G010082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cdf2aca2f528fcfb : q11EdgeS005G010082E2AtanH3 = N3.frac (143736539284505184294403050131967247307905258122175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanH3_exact : hsum (-q11EdgeS005G010082E2AtanDown ^ 2) 3 3 = q11EdgeS005G010082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge8 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (-10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E2AtanH3 = N3.frac (143736539284505184294403050131967247307905258122175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdf2aca2f528fcfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E2AtanH4 = N3.frac (13205483288842559654108087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a42fc14b3d606b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10300080768706807517761 : Int) * (13205483288842559654108087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-136017544464886372537392615277824519718866233207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH4) = N3.frac (-136017544464886372537392615277824519718866233207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-136017544464886372537392615277824519718866233207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143736539284505184294403050131967247307905258122175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH4)) = N3.frac (143736539284505184294403050131967247307905258122175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143736539284505184294403050131967247307905258122175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143736539284505184294403050131967247307905258122175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH4)) = q11EdgeS005G010082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E2AtanDown ^ 2) 3 2 q11EdgeS005G010082E2AtanH4 q11EdgeS005G010082E2AtanH3 q11EdgeS005G010082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e75b8d52f6164800 : q11EdgeS005G010082E2AtanH2 = N3.frac (173860360867313761203253371088559591232555835978475031827613089288097607699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanH2_exact : hsum (-q11EdgeS005G010082E2AtanDown ^ 2) 2 4 = q11EdgeS005G010082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge8 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (-10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E2AtanH2 = N3.frac (173860360867313761203253371088559591232555835978475031827613089288097607699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e75b8d52f6164800
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E2AtanH3 = N3.frac (143736539284505184294403050131967247307905258122175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdf2aca2f528fcfb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10300080768706807517761 : Int) * (143736539284505184294403050131967247307905258122175 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-211499709149257485098616296997868366873013962442249005285184927974350025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH3) = N3.frac (-211499709149257485098616296997868366873013962442249005285184927974350025) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-211499709149257485098616296997868366873013962442249005285184927974350025 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173860360867313761203253371088559591232555835978475031827613089288097607699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH3)) = N3.frac (173860360867313761203253371088559591232555835978475031827613089288097607699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173860360867313761203253371088559591232555835978475031827613089288097607699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173860360867313761203253371088559591232555835978475031827613089288097607699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH3)) = q11EdgeS005G010082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E2AtanDown ^ 2) 2 3 q11EdgeS005G010082E2AtanH3 q11EdgeS005G010082E2AtanH2 q11EdgeS005G010082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f144d6380689061 : q11EdgeS005G010082E2AtanH1 = N3.frac (350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanH1_exact : hsum (-q11EdgeS005G010082E2AtanDown ^ 2) 1 5 = q11EdgeS005G010082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge8 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (-10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E2AtanH1 = N3.frac (350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f144d6380689061
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E2AtanH2 = N3.frac (173860360867313761203253371088559591232555835978475031827613089288097607699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e75b8d52f6164800
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10300080768706807517761 : Int) * (173860360867313761203253371088559591232555835978475031827613089288097607699 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1790775759409844081693032327216468090293049988832064746215565666193591659264511761531612552841939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH2) = N3.frac (-1790775759409844081693032327216468090293049988832064746215565666193591659264511761531612552841939) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1790775759409844081693032327216468090293049988832064746215565666193591659264511761531612552841939 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH2)) = N3.frac (350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH2)) = q11EdgeS005G010082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E2AtanDown ^ 2) 1 4 q11EdgeS005G010082E2AtanH2 q11EdgeS005G010082E2AtanH1 q11EdgeS005G010082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e4490f8aef354225 : q11EdgeS005G010082E2AtanH0 = N3.frac (1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanH0_exact : hsum (-q11EdgeS005G010082E2AtanDown ^ 2) 0 6 = q11EdgeS005G010082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge8 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (-10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E2AtanH0 = N3.frac (1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4490f8aef354225
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E2AtanH1 = N3.frac (350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f144d6380689061
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10300080768706807517761 : Int) * (350647085167540319513485549190759630819153196200015642295046299624472663094541178992257131791693101 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3611693298537280098762826755910872788899804599162802224204496246231530259505968752972647187671175154528717607237318666861 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH1) = N3.frac (-3611693298537280098762826755910872788899804599162802224204496246231530259505968752972647187671175154528717607237318666861) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3611693298537280098762826755910872788899804599162802224204496246231530259505968752972647187671175154528717607237318666861 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH1)) = N3.frac (1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082E2AtanDown ^ 2)) * q11EdgeS005G010082E2AtanH1)) = q11EdgeS005G010082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E2AtanDown ^ 2) 0 5 q11EdgeS005G010082E2AtanH1 q11EdgeS005G010082E2AtanH0 q11EdgeS005G010082E2AtanH1_exact hBridge33
theorem q11EdgeS005G010082E2AtanP0_exact : (q11EdgeS005G010082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G010082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80417be52cf5024f : q11EdgeS005G010082E2AtanP1 = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanP1_exact : (q11EdgeS005G010082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G010082E2AtanP1 = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80417be52cf5024f
  have hBridge2 : q11EdgeS005G010082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge10 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10300080768706807517761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E2AtanP0 * (q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10300080768706807517761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10300080768706807517761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E2AtanP0 * (q11EdgeS005G010082E2AtanDown ^ 2)) = q11EdgeS005G010082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2AtanDown ^ 2) 0 q11EdgeS005G010082E2AtanP0 q11EdgeS005G010082E2AtanP1 q11EdgeS005G010082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f2873839725992f6 : q11EdgeS005G010082E2AtanP2 = N3.frac (106091663841883818865235365908059466330453121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanP2_exact : (q11EdgeS005G010082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G010082E2AtanP2 = N3.frac (106091663841883818865235365908059466330453121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2873839725992f6
  have hBridge2 : q11EdgeS005G010082E2AtanP1 = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80417be52cf5024f
  have hBridge3 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge10 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10300080768706807517761 : Int) * (10300080768706807517761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106091663841883818865235365908059466330453121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E2AtanP1 * (q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (106091663841883818865235365908059466330453121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106091663841883818865235365908059466330453121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106091663841883818865235365908059466330453121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E2AtanP1 * (q11EdgeS005G010082E2AtanDown ^ 2)) = q11EdgeS005G010082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2AtanDown ^ 2) 1 q11EdgeS005G010082E2AtanP1 q11EdgeS005G010082E2AtanP2 q11EdgeS005G010082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9ce033cde91a0ad6 : q11EdgeS005G010082E2AtanP3 = N3.frac (1092752706457894901159422714981334518105149799479082853816385382081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanP3_exact : (q11EdgeS005G010082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G010082E2AtanP3 = N3.frac (1092752706457894901159422714981334518105149799479082853816385382081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ce033cde91a0ad6
  have hBridge2 : q11EdgeS005G010082E2AtanP2 = N3.frac (106091663841883818865235365908059466330453121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2873839725992f6
  have hBridge3 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge10 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106091663841883818865235365908059466330453121 : Int) * (10300080768706807517761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1092752706457894901159422714981334518105149799479082853816385382081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E2AtanP2 * (q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (1092752706457894901159422714981334518105149799479082853816385382081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1092752706457894901159422714981334518105149799479082853816385382081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1092752706457894901159422714981334518105149799479082853816385382081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E2AtanP2 * (q11EdgeS005G010082E2AtanDown ^ 2)) = q11EdgeS005G010082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2AtanDown ^ 2) 2 q11EdgeS005G010082E2AtanP2 q11EdgeS005G010082E2AtanP3 q11EdgeS005G010082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a4cc34ab736bf375 : q11EdgeS005G010082E2AtanP4 = N3.frac (11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanP4_exact : (q11EdgeS005G010082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G010082E2AtanP4 = N3.frac (11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4cc34ab736bf375
  have hBridge2 : q11EdgeS005G010082E2AtanP3 = N3.frac (1092752706457894901159422714981334518105149799479082853816385382081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ce033cde91a0ad6
  have hBridge3 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge10 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1092752706457894901159422714981334518105149799479082853816385382081 : Int) * (10300080768706807517761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E2AtanP3 * (q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E2AtanP3 * (q11EdgeS005G010082E2AtanDown ^ 2)) = q11EdgeS005G010082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2AtanDown ^ 2) 3 q11EdgeS005G010082E2AtanP3 q11EdgeS005G010082E2AtanP4 q11EdgeS005G010082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b643da96a1a316be : q11EdgeS005G010082E2AtanP5 = N3.frac (115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanP5_exact : (q11EdgeS005G010082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G010082E2AtanP5 = N3.frac (115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b643da96a1a316be
  have hBridge2 : q11EdgeS005G010082E2AtanP4 = N3.frac (11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4cc34ab736bf375
  have hBridge3 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge10 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11255441136739278501175550178311499159021077689562645763833583919995655295786037178640641 : Int) * (10300080768706807517761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E2AtanP4 * (q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E2AtanP4 * (q11EdgeS005G010082E2AtanDown ^ 2)) = q11EdgeS005G010082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2AtanDown ^ 2) 4 q11EdgeS005G010082E2AtanP4 q11EdgeS005G010082E2AtanP5 q11EdgeS005G010082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0852cf0fa76393a4 : q11EdgeS005G010082E2AtanP6 = N3.frac (1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanP6_exact : (q11EdgeS005G010082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G010082E2AtanP6 = N3.frac (1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0852cf0fa76393a4
  have hBridge2 : q11EdgeS005G010082E2AtanP5 = N3.frac (115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b643da96a1a316be
  have hBridge3 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101489313569 : Int) * (101489313569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10300080768706807517761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E2AtanDown ^ 2) = (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanDown) := pow_two q11EdgeS005G010082E2AtanDown
  have hBridge10 : (q11EdgeS005G010082E2AtanDown ^ 2) = N3.frac (10300080768706807517761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115931952795839731131317887402291206343117027675728408895697878276904257033663726120168569928890139193443924801 : Int) * (10300080768706807517761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E2AtanP5 * (q11EdgeS005G010082E2AtanDown ^ 2)) = N3.frac (1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E2AtanP5 * (q11EdgeS005G010082E2AtanDown ^ 2)) = q11EdgeS005G010082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E2AtanDown ^ 2) 5 q11EdgeS005G010082E2AtanP5 q11EdgeS005G010082E2AtanP6 q11EdgeS005G010082E2AtanP5_exact hBridge19
def q11EdgeS005G010082E2AtanSeries : QI := ⟨((2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393 : Rat) / (6435 * 2 ^ 520)), ((2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G010082E2AtanShifted : QI := ⟨((1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G010082E2AtanPositive : QI := ⟨((1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G010082E2AtanValue : QI := ⟨((-808739499139 : Rat) / 1099511627776), ((-808739499137 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b24aeab035d71dbc : q11EdgeS005G010082E2AtanSeries.lo = N3.frac (2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d9d0629ea2e9efa : q11EdgeS005G010082E2AtanSeries.hi = N3.frac (2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanSeries_exact : atser q11EdgeS005G010082E2AtanRatio = q11EdgeS005G010082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082E2AtanRatio q11EdgeS005G010082E2AtanDown q11EdgeS005G010082E2AtanUp q11EdgeS005G010082E2AtanH0 q11EdgeS005G010082E2AtanP6 q11EdgeS005G010082E2AtanSeries
    q11EdgeS005G010082E2AtanDown_exact q11EdgeS005G010082E2AtanUp_exact q11EdgeS005G010082E2AtanH0_exact q11EdgeS005G010082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E2AtanDown = N3.frac (101489313569) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082E2AtanUp = N3.frac (50744656785) (549755813888) := by simp only [q11EdgeS005G010082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082E2AtanH0 = N3.frac (1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4490f8aef354225
  have hBridge7 : q11EdgeS005G010082E2AtanP6 = N3.frac (1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0852cf0fa76393a4
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101489313569 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (101489313569 : Int) * (1274601996354482471780917163385580005004304562851302836626971885241389042638830422588701802685997051406243352519272690554259 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (129358481683693466457287695865253134780818454973993342306613927944210415805492971973521537969434721195577644008150272207479496059440371 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanH0) = N3.frac (129358481683693466457287695865253134780818454973993342306613927944210415805492971973521537969434721195577644008150272207479496059440371) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101489313569 : Int) * (1194108477471054220820791158895237565913691245915550729256831769897504764946461495718985327317206936401562789094206206261540355890561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (121189249705460993937882242479781668947762916846973618454873221830609116080323070236008852990606116297720046404024107148423360403925001576322209 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanP6) = N3.frac (121189249705460993937882242479781668947762916846973618454873221830609116080323070236008852990606116297720046404024107148423360403925001576322209) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (121189249705460993937882242479781668947762916846973618454873221830609116080323070236008852990606116297720046404024107148423360403925001576322209 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (121189249705460993937882242479781668947762916846973618454873221830609116080323070236008852990606116297720046404024107148423360403925001576322209 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanP6) / (13 : Rat)) = N3.frac (121189249705460993937882242479781668947762916846973618454873221830609116080323070236008852990606116297720046404024107148423360403925001576322209) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((129358481683693466457287695865253134780818454973993342306613927944210415805492971973521537969434721195577644008150272207479496059440371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (121189249705460993937882242479781668947762916846973618454873221830609116080323070236008852990606116297720046404024107148423360403925001576322209 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanH0) - ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanP6) / (13 : Rat))) = N3.frac (2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((129358481683693466457287695865253134780818454973993342306613927944210415805492971973521537969434721195577644008150272207479496059440371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (121189249705460993937882242479781668947762916846973618454873221830609116080323070236008852990606116297720046404024107148423360403925001576322209 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2033002510416380545042738930695755708670415352938492472786069592779700729270118438128842710813423369618014053937935283008319094352950847917713679486094206100303 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanH0) + ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanP6) / (13 : Rat))) = N3.frac (2033002510416380545042738930695755708670415352938492472786069592779700729270118438128842710813423369618014053937935283008319094352950847917713679486094206100303) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((50744656785 : Int) * 1099511627776 - (101489313569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082E2AtanUp - q11EdgeS005G010082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2033002510416380545042738930695755708670415352938492472786069592779700729270118438128842710813423369618014053937935283008319094352950847917713679486094206100303 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanH0) + ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G010082E2AtanUp - q11EdgeS005G010082E2AtanDown)) = N3.frac (2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082E2AtanSeries.lo = N3.frac (2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b24aeab035d71dbc
  have hBridge52 : q11EdgeS005G010082E2AtanSeries.hi = N3.frac (2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d9d0629ea2e9efa
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanH0) - ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanP6) / (13 : Rat))) = q11EdgeS005G010082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanH0) + ((q11EdgeS005G010082E2AtanDown * q11EdgeS005G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G010082E2AtanUp - q11EdgeS005G010082E2AtanDown)) = q11EdgeS005G010082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b7f0a35a7ef380bf : q11EdgeS005G010082E2AtanShifted.lo = N3.frac (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ee1f8a1f4172933 : q11EdgeS005G010082E2AtanShifted.hi = N3.frac (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanShifted_exact : atanS q11EdgeS005G010082E2AtanReduced = q11EdgeS005G010082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082E2AtanReduced q11EdgeS005G010082E2AtanRatio q11EdgeS005G010082E2AtanIndex q11EdgeS005G010082E2AtanSeries q11EdgeS005G010082E2AtanShifted
    q11EdgeS005G010082E2AtanIndex_exact q11EdgeS005G010082E2AtanRatio_exact q11EdgeS005G010082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082E2AtanSeries.lo = N3.frac (2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b24aeab035d71dbc
  have hBridge9 : q11EdgeS005G010082E2AtanSeries.hi = N3.frac (2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d9d0629ea2e9efa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2033002510416260567685530524311757205250360369086234187498391088897430404780506135103923190973889720853553353882800540162379110486873908790913793734533647113393 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G010082E2AtanSeries.lo) = N3.frac (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2033002510436468996964022340704696286844134378115984701834118682135479404305307705268147902578897539391227624772348769310085345971283055641209899602040183382863 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G010082E2AtanSeries.hi) = N3.frac (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082E2AtanShifted.lo = N3.frac (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7f0a35a7ef380bf
  have hBridge21 : q11EdgeS005G010082E2AtanShifted.hi = N3.frac (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ee1f8a1f4172933
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G010082E2AtanSeries.lo) = q11EdgeS005G010082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G010082E2AtanSeries.hi) = q11EdgeS005G010082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1b698e24fb5f6951 : q11EdgeS005G010082E2AtanPositive.lo = N3.frac (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96db0d48d6e7286c : q11EdgeS005G010082E2AtanPositive.hi = N3.frac (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E2AtanPositive_exact : atanP q11EdgeS005G010082E2AtanMagnitude = q11EdgeS005G010082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082E2AtanMagnitude q11EdgeS005G010082E2AtanReduced q11EdgeS005G010082E2AtanShifted q11EdgeS005G010082E2AtanPositive
    q11EdgeS005G010082E2AtanReduced_exact q11EdgeS005G010082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E2AtanMagnitude = N3.frac (11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (11718209599644933848719 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082E2AtanShifted.lo = N3.frac (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7f0a35a7ef380bf
  have hBridge10 : q11EdgeS005G010082E2AtanShifted.hi = N3.frac (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ee1f8a1f4172933
  have hBridge11 : q11EdgeS005G010082E2AtanPositive.lo = N3.frac (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b698e24fb5f6951
  have hBridge12 : q11EdgeS005G010082E2AtanPositive.hi = N3.frac (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96db0d48d6e7286c
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082E2AtanShifted.lo = q11EdgeS005G010082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082E2AtanShifted.hi = q11EdgeS005G010082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082E2AtanValue_exact : atanI q11EdgeS005G010082E2AtanArgument = q11EdgeS005G010082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082E2AtanArgument q11EdgeS005G010082E2AtanMagnitude q11EdgeS005G010082E2AtanPositive q11EdgeS005G010082E2AtanValue
    q11EdgeS005G010082E2AtanMagnitude_exact q11EdgeS005G010082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E2AtanArgument = N3.frac (-11718209599644933848719) (12948984616150000000000) := by simp only [q11EdgeS005G010082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-11718209599644933848719 : Int) * 1 < (0 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082E2AtanPositive.lo = N3.frac (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b698e24fb5f6951
  have hBridge10 : q11EdgeS005G010082E2AtanPositive.hi = N3.frac (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96db0d48d6e7286c
  have hBridge11 : (-q11EdgeS005G010082E2AtanPositive.hi) = N3.frac (-1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-808739499139 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (-1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1299433487685393994673868400839081795135345035687367283105594909988975727801047687083443392966749523826016153770081187813554140028182349902322891870880643677493557925754437632 rfl
  have hInt14 : (-1549370245483802309157347214724756884665927033847335910591262152505203829851814982376345094486787594770942867956597071489179453297350303259291664195339058343143536822319680543 : Int) * 1099511627776 < ((-808739499139 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 806993368495773298679619169069478259316064120941344908926903085380886370185360388983940911444969801300579427466003717880877164559094900527494015632882812322506442074245562367 rfl
  have hBridge15 : (rdn (-q11EdgeS005G010082E2AtanPositive.hi)) = N3.frac (-808739499139) 1099511627776 := root129_rdn_cert (-808739499139 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G010082E2AtanPositive.lo) = N3.frac (-1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-808739499137 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (-1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1312014027732651009355467370928704493678646872014764848292970369911215722247422717139008877291305971133595978473296924843239949019941665450527827376596243292602944278377791487 rfl
  have hInt19 : (-1549370245481875083157459814778123610744749334295677766878999808019323923704856797529070867649859248434065177971953473011019960197535770358383141983892713531614667485616698337 : Int) * 1099511627776 ≤ (-808739499137 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 794412828448516283998020198979855560772762284613947343739527625458646375738985358928375427120413353992999602762787980851191355567335584979289080127167212707397055721622208512 rfl
  have hBridge20 : (rup (-q11EdgeS005G010082E2AtanPositive.lo)) = N3.frac (-808739499137) 1099511627776 := root129_rup_cert (-808739499137 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G010082E2AtanValue.lo = N3.frac (-808739499139) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G010082E2AtanValue.hi = N3.frac (-808739499137) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-808739499139 : Int) * 1099511627776 = (-808739499139 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G010082E2AtanPositive.hi)) = q11EdgeS005G010082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-808739499137 : Int) * 1099511627776 = (-808739499137 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G010082E2AtanPositive.lo)) = q11EdgeS005G010082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G010082E2 : EV := ⟨⟨((-271123990309 : Rat) / 1099511627776), ((-8472624697 : Rat) / 34359738368)⟩, ⟨((938943774217 : Rat) / 2199023255552), ((938943774219 : Rat) / 2199023255552)⟩, ⟨((-808739499139 : Rat) / 1099511627776), ((-808739499137 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G010082E2AtU_exact : edge q11EdgeS005G010082E2U q11EdgeS005G010082Y = q11EdgeS005G010082E2 := by
  refine q11Edge082_exact q11EdgeS005G010082E2U q11EdgeS005G010082Y q11EdgeS005G010082E2LogArgument q11EdgeS005G010082E2AtanArgument q11EdgeS005G010082E2LogValue q11EdgeS005G010082E2AtanValue q11EdgeS005G010082E2
    q11EdgeS005G010082E2LogArgument_exact q11EdgeS005G010082E2AtanArgument_exact q11EdgeS005G010082E2LogValue_exact q11EdgeS005G010082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E2U = N3.frac (-11718209599644933848719) (11394851455513409845000) := by simp only [q11EdgeS005G010082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (11394851455513409845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-11718209599644933848719 : Int) * 1 < (0 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G010082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082E2LogValue.lo = N3.frac (938943774217) (1099511627776) := by simp only [q11EdgeS005G010082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082E2LogValue.hi = N3.frac (938943774219) (1099511627776) := by simp only [q11EdgeS005G010082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (938943774217 : Int) * (2199023255552 : Int) = (938943774217 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.lo) = N3.frac (938943774217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (938943774219 : Int) * (2199023255552 : Int) = (938943774219 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.hi) = N3.frac (938943774219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082E2AtanValue.lo = N3.frac (-808739499139) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082E2AtanValue.hi = N3.frac (-808739499137) (1099511627776) := by simp only [q11EdgeS005G010082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((938943774219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1260079481333 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1260079481333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-11718209599644933848719 : Int) * (-1260079481333 : Int) * (25057543344234544216944347709440000 : Int) = (14765875474471969825054933006462427 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.hi) - (1 : Rat))) = N3.frac (14765875474471969825054933006462427) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1505861979821787513037520896 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (-808739499139 : Int) * (1505861979821787513037520896 : Int) = (-1258696554425933554146015625 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082E2AtanValue.lo) = N3.frac (-1258696554425933554146015625) (1505861979821787513037520896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1505861979821787513037520896 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((14765875474471969825054933006462427 : Int) * 1505861979821787513037520896 + (-1258696554425933554146015625 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (-6178835191175564515934766993537573 : Int) * 25057543344234544216944347709440000 * 1505861979821787513037520896 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E2AtanValue.lo)) = N3.frac (-6178835191175564515934766993537573) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((938943774217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1260079481335 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1260079481335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5011508668846908843388869541888000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-11718209599644933848719 : Int) * (-1260079481335 : Int) * (5011508668846908843388869541888000 : Int) = (2953175094899081248850844574831973 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.lo) - (1 : Rat))) = N3.frac (2953175094899081248850844574831973) (5011508668846908843388869541888000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (529086641559006423499669504 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (-808739499137 : Int) * (529086641559006423499669504 : Int) = (-442244735337747854783046875 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082E2AtanValue.hi) = N3.frac (-442244735337747854783046875) (529086641559006423499669504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5011508668846908843388869541888000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (529086641559006423499669504 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5011508668846908843388869541888000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2953175094899081248850844574831973 : Int) * 529086641559006423499669504 + (-442244735337747854783046875 : Int) * 5011508668846908843388869541888000) * (5011508668846908843388869541888000 : Int) = (-1235767038220066431654175425168027 : Int) * 5011508668846908843388869541888000 * 529086641559006423499669504 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E2AtanValue.hi)) = N3.frac (-1235767038220066431654175425168027) (5011508668846908843388869541888000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt79 : (-271123990309 : Int) * 25057543344234544216944347709440000 ≤ (-6178835191175564515934766993537573 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-6178835191175564515934766993537573 : Int) * 1099511627776 < ((-271123990309 : Int)+1) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E2AtanValue.lo))) = N3.frac (-271123990309) 1099511627776 := root129_rdn_cert (-271123990309 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5011508668846908843388869541888000 : Nat) := by decide +kernel
  have hInt83 : ((-271123990304 : Int)-1) * 5011508668846908843388869541888000 < (-1235767038220066431654175425168027 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1235767038220066431654175425168027 : Int) * 1099511627776 ≤ (-271123990304 : Int) * 5011508668846908843388869541888000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E2AtanValue.hi))) = N3.frac (-271123990304) 1099511627776 := root129_rup_cert (-271123990304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082E2.g.lo = N3.frac (-271123990309) (1099511627776) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-271123990309 : Int) * 1099511627776 = (-271123990309 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E2AtanValue.lo))) = q11EdgeS005G010082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082E2.g.hi = N3.frac (-8472624697) (34359738368) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-271123990304 : Int) * 34359738368 = (-8472624697 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E2AtanValue.hi))) = q11EdgeS005G010082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082E2.l.lo = N3.frac (938943774217) (2199023255552) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (938943774217 : Int) * 2199023255552 = (938943774217 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.lo) = q11EdgeS005G010082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082E2.l.hi = N3.frac (938943774219) (2199023255552) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (938943774219 : Int) * 2199023255552 = (938943774219 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E2LogValue.hi) = q11EdgeS005G010082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082E2.a.lo = N3.frac (-808739499139) (1099511627776) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-808739499139 : Int) * 1099511627776 = (-808739499139 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082E2AtanValue.lo = q11EdgeS005G010082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082E2.a.hi = N3.frac (-808739499137) (1099511627776) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-808739499137 : Int) * 1099511627776 = (-808739499137 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082E2AtanValue.hi = q11EdgeS005G010082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082E2_exact : edge (q11EdgeS005G010082X - 2) q11EdgeS005G010082Y = q11EdgeS005G010082E2 := by
  rw [q11EdgeS005G010082E2U_exact]
  exact q11EdgeS005G010082E2AtU_exact

end Li2Lean.P0.Q11Data
end
