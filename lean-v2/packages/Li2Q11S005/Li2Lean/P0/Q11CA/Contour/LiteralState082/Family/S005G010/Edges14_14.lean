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

def q11EdgeS005G010082E0U : Rat := ((11071493311381885841281 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082E0LogArgument : Rat := ((290254166733263198636584735138552897123720961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082E0AtanArgument : Rat := ((11071493311381885841281 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082E0U_exact : q11EdgeS005G010082X = q11EdgeS005G010082E0U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E0U = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11071493311381885841281 : Int) * 11394851455513409845000 = (11071493311381885841281 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082X = q11EdgeS005G010082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G010082E0LogArgument_exact : q11EdgeS005G010082E0U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082E0LogArgument := by
  have hBridge1 : q11EdgeS005G010082E0U = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11071493311381885841281 : Int) * (11071493311381885841281 : Int) * (129842639693216074863882738618942924025000000 : Int) = (122577964143973835795762235138552897123720961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E0U * q11EdgeS005G010082E0U) = N3.frac (122577964143973835795762235138552897123720961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0U ^ 2) = (q11EdgeS005G010082E0U * q11EdgeS005G010082E0U) := pow_two q11EdgeS005G010082E0U
  have hBridge8 : (q11EdgeS005G010082E0U ^ 2) = N3.frac (122577964143973835795762235138552897123720961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((122577964143973835795762235138552897123720961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (290254166733263198636584735138552897123720961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082E0U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (290254166733263198636584735138552897123720961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082E0LogArgument = N3.frac (290254166733263198636584735138552897123720961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (290254166733263198636584735138552897123720961 : Int) * 129842639693216074863882738618942924025000000 = (290254166733263198636584735138552897123720961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082E0U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082E0AtanArgument_exact : q11EdgeS005G010082E0U / q11EdgeS005G010082Y = q11EdgeS005G010082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G010082E0U = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11071493311381885841281 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (11071493311381885841281 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E0U / q11EdgeS005G010082Y) = N3.frac (11071493311381885841281) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082E0AtanArgument = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11071493311381885841281 : Int) * 12948984616150000000000 = (11071493311381885841281 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082E0U / q11EdgeS005G010082Y) = q11EdgeS005G010082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082E0LogK : Int := 1
def q11EdgeS005G010082E0LogDown : Rat := ((1228940785891 : Rat) / 1099511627776)
def q11EdgeS005G010082E0LogUp : Rat := ((307235196473 : Rat) / 274877906944)
def q11EdgeS005G010082E0LogY : Rat := ((129429158115 : Rat) / 2328452413667)
theorem q11EdgeS005G010082E0LogK_exact : logRed q11EdgeS005G010082E0LogArgument = q11EdgeS005G010082E0LogK := by
  have hBridge1 : q11EdgeS005G010082E0LogArgument = N3.frac (290254166733263198636584735138552897123720961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-29641651563776348534593841953984678256175359 : Int) * 290254166733263198636584735138552897123720961 + (66261845073157023080122458272366822204756264 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082E0LogArgument.num = (290254166733263198636584735138552897123720961 : Int) ∧ q11EdgeS005G010082E0LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-29641651563776348534593841953984678256175359) (66261845073157023080122458272366822204756264) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 290254166733263198636584735138552897123720961 := by decide +kernel
  have hInt6 : (290254166733263198636584735138552897123720961 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 290254166733263198636584735138552897123720961 = 147 := N3.log2 hInt5 hInt6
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
  have hInt21 : (290254166733263198636584735138552897123720961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (290254166733263198636584735138552897123720961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082E0LogArgument / pow2z (1 : Int)) = N3.frac (290254166733263198636584735138552897123720961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (290254166733263198636584735138552897123720961 : Int) * 3 ≤ (4 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (259685279386432149727765477237885848050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 259685279386432149727765477237885848050000000 ≤ (290254166733263198636584735138552897123720961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 146 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 290254166733263198636584735138552897123720961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G010082E0LogDown_exact : rdn (q11EdgeS005G010082E0LogArgument / pow2z q11EdgeS005G010082E0LogK) = q11EdgeS005G010082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G010082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogArgument = N3.frac (290254166733263198636584735138552897123720961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (290254166733263198636584735138552897123720961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (290254166733263198636584735138552897123720961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E0LogArgument / pow2z q11EdgeS005G010082E0LogK) = N3.frac (290254166733263198636584735138552897123720961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : (1228940785891 : Int) * 259685279386432149727765477237885848050000000 ≤ (290254166733263198636584735138552897123720961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (290254166733263198636584735138552897123720961 : Int) * 1099511627776 < ((1228940785891 : Int)+1) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082E0LogArgument / pow2z q11EdgeS005G010082E0LogK)) = N3.frac (1228940785891) 1099511627776 := root129_rdn_cert (1228940785891 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082E0LogDown = N3.frac (1228940785891) (1099511627776) := by simp only [q11EdgeS005G010082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1228940785891 : Int) * 1099511627776 = (1228940785891 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082E0LogArgument / pow2z q11EdgeS005G010082E0LogK)) = q11EdgeS005G010082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082E0LogUp_exact : rup (q11EdgeS005G010082E0LogArgument / pow2z q11EdgeS005G010082E0LogK) = q11EdgeS005G010082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G010082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogArgument = N3.frac (290254166733263198636584735138552897123720961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (290254166733263198636584735138552897123720961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (290254166733263198636584735138552897123720961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E0LogArgument / pow2z q11EdgeS005G010082E0LogK) = N3.frac (290254166733263198636584735138552897123720961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : ((1228940785892 : Int)-1) * 259685279386432149727765477237885848050000000 < (290254166733263198636584735138552897123720961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (290254166733263198636584735138552897123720961 : Int) * 1099511627776 ≤ (1228940785892 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082E0LogArgument / pow2z q11EdgeS005G010082E0LogK)) = N3.frac (1228940785892) 1099511627776 := root129_rup_cert (1228940785892 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082E0LogUp = N3.frac (307235196473) (274877906944) := by simp only [q11EdgeS005G010082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1228940785892 : Int) * 274877906944 = (307235196473 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082E0LogArgument / pow2z q11EdgeS005G010082E0LogK)) = q11EdgeS005G010082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082E0LogY_exact : logCoordinate q11EdgeS005G010082E0LogDown = q11EdgeS005G010082E0LogY := by
  have hBridge1 : q11EdgeS005G010082E0LogDown = N3.frac (1228940785891) (1099511627776) := by simp only [q11EdgeS005G010082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1228940785891 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (129429158115 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082E0LogDown - (1 : Rat)) = N3.frac (129429158115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1228940785891 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2328452413667 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082E0LogDown + (1 : Rat)) = N3.frac (2328452413667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129429158115 : Int) * 1099511627776 * (2328452413667 : Int) = (129429158115 : Int) * 1099511627776 * (2328452413667 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082E0LogDown - (1 : Rat)) / (q11EdgeS005G010082E0LogDown + (1 : Rat))) = N3.frac (129429158115) (2328452413667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082E0LogDown = ((q11EdgeS005G010082E0LogDown - (1 : Rat)) / (q11EdgeS005G010082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082E0LogDown = N3.frac (129429158115) (2328452413667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (129429158115 : Int) * 2328452413667 = (129429158115 : Int) * 2328452413667 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082E0LogDown = q11EdgeS005G010082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082E0LogH0 : Rat := ((361087359941087196893986364386613265825593501232214238596980511213649368934105552125283926075486195586836088467044193125860348 : Rat) / 360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573)
def q11EdgeS005G010082E0LogH1 : Rat := ((66655473797149656776581736708424875097963619714793310409866425796383987817960258373834823725396743437 : Rat) / 199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471)
def q11EdgeS005G010082E0LogH2 : Rat := ((12298571196310645076553552147138818554372052886366347001985302907995096104288 : Rat) / 61357114845955281374179009997359793469530738003559103777997737226763570647065)
def q11EdgeS005G010082E0LogH3 : Rat := ((324121034908172717634592430047162519088844809248231 : Rat) / 2263394165745587415183240723900812929562913326570717)
def q11EdgeS005G010082E0LogH4 : Rat := ((59789364232561678005434804 : Rat) / 536747373628456130750302011)
def q11EdgeS005G010082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082E0LogP1 : Rat := ((16751906970357670353225 : Rat) / 5421690642711678088386889)
def q11EdgeS005G010082E0LogP2 : Rat := ((280626387143517901866432407038076096267900625 : Rat) / 29394729425267369028353775635075492591726147098321)
def q11EdgeS005G010082E0LogP3 : Rat := ((4701027130855787669609942695224701778256531120581425370772948265625 : Rat) / 159369129470013717855010415577557905115664254554698970851942174614970313369)
def q11EdgeS005G010082E0LogP4 : Rat := ((78751169161223589561792354089760255237120005732664189231747749818111185903690744875390625 : Rat) / 864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041)
def q11EdgeS005G010082E0LogP5 : Rat := ((1319232259595717462199385150420731519587078450605684056842830100942660466436545495167044701960900573453603515625 : Rat) / 4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449)
def q11EdgeS005G010082E0LogP6 : Rat := ((22099656085042199005444006791449705447598273818611760829017202494310883458554641317712519941385562392844137863261196833832695556640625 : Rat) / 25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161)
theorem q11EdgeS005G010082E0LogH6_exact : hsum (q11EdgeS005G010082E0LogY ^ 2) 6 0 = q11EdgeS005G010082E0LogH6 := by
  have hBridge1 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge8 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082E0LogH5_exact : hsum (q11EdgeS005G010082E0LogY ^ 2) 5 1 = q11EdgeS005G010082E0LogH5 := by
  have hBridge1 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge8 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16751906970357670353225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5421690642711678088386889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH6)) = q11EdgeS005G010082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 5 0 q11EdgeS005G010082E0LogH6 q11EdgeS005G010082E0LogH5 q11EdgeS005G010082E0LogH6_exact hBridge32
theorem q11EdgeS005G010082E0LogH4_exact : hsum (q11EdgeS005G010082E0LogY ^ 2) 4 2 = q11EdgeS005G010082E0LogH4 := by
  have hBridge1 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge8 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogH4 = N3.frac (59789364232561678005434804) (536747373628456130750302011) := by simp only [q11EdgeS005G010082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59638597069828458972255779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16751906970357670353225 : Int) * (1 : Int) * (59638597069828458972255779 : Int) = (16751906970357670353225 : Int) * 5421690642711678088386889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH5) = N3.frac (16751906970357670353225) (59638597069828458972255779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59638597069828458972255779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (536747373628456130750302011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59638597069828458972255779 + (16751906970357670353225 : Int) * 9) * (536747373628456130750302011 : Int) = (59789364232561678005434804 : Int) * 9 * 59638597069828458972255779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH5)) = N3.frac (59789364232561678005434804) (536747373628456130750302011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (536747373628456130750302011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (536747373628456130750302011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59789364232561678005434804 : Int) * 536747373628456130750302011 = (59789364232561678005434804 : Int) * 536747373628456130750302011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH5)) = q11EdgeS005G010082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 4 1 q11EdgeS005G010082E0LogH5 q11EdgeS005G010082E0LogH4 q11EdgeS005G010082E0LogH5_exact hBridge32
theorem q11EdgeS005G010082E0LogH3_exact : hsum (q11EdgeS005G010082E0LogY ^ 2) 3 3 = q11EdgeS005G010082E0LogH3 := by
  have hBridge1 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge8 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogH3 = N3.frac (324121034908172717634592430047162519088844809248231) (2263394165745587415183240723900812929562913326570717) := by simp only [q11EdgeS005G010082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E0LogH4 = N3.frac (59789364232561678005434804) (536747373628456130750302011) := by simp only [q11EdgeS005G010082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (536747373628456130750302011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (323342023677941059311891531985830418508987618081531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16751906970357670353225 : Int) * (59789364232561678005434804 : Int) * (323342023677941059311891531985830418508987618081531 : Int) = (111287318604522617528699723047442939979598738100 : Int) * 5421690642711678088386889 * 536747373628456130750302011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH4) = N3.frac (111287318604522617528699723047442939979598738100) (323342023677941059311891531985830418508987618081531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (323342023677941059311891531985830418508987618081531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2263394165745587415183240723900812929562913326570717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 323342023677941059311891531985830418508987618081531 + (111287318604522617528699723047442939979598738100 : Int) * 7) * (2263394165745587415183240723900812929562913326570717 : Int) = (324121034908172717634592430047162519088844809248231 : Int) * 7 * 323342023677941059311891531985830418508987618081531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH4)) = N3.frac (324121034908172717634592430047162519088844809248231) (2263394165745587415183240723900812929562913326570717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2263394165745587415183240723900812929562913326570717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2263394165745587415183240723900812929562913326570717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (324121034908172717634592430047162519088844809248231 : Int) * 2263394165745587415183240723900812929562913326570717 = (324121034908172717634592430047162519088844809248231 : Int) * 2263394165745587415183240723900812929562913326570717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH4)) = q11EdgeS005G010082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 3 2 q11EdgeS005G010082E0LogH4 q11EdgeS005G010082E0LogH3 q11EdgeS005G010082E0LogH4_exact hBridge32
theorem q11EdgeS005G010082E0LogH2_exact : hsum (q11EdgeS005G010082E0LogY ^ 2) 2 4 = q11EdgeS005G010082E0LogH2 := by
  have hBridge1 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge8 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogH2 = N3.frac (12298571196310645076553552147138818554372052886366347001985302907995096104288) (61357114845955281374179009997359793469530738003559103777997737226763570647065) := by simp only [q11EdgeS005G010082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E0LogH3 = N3.frac (324121034908172717634592430047162519088844809248231) (2263394165745587415183240723900812929562913326570717) := by simp only [q11EdgeS005G010082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2263394165745587415183240723900812929562913326570717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12271422969191056274835801999471958693906147600711820755599547445352714129413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16751906970357670353225 : Int) * (324121034908172717634592430047162519088844809248231 : Int) * (12271422969191056274835801999471958693906147600711820755599547445352714129413 : Int) = (5429645423917760343550029533371972093181057130905249277151092528476394975 : Int) * 5421690642711678088386889 * 2263394165745587415183240723900812929562913326570717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH3) = N3.frac (5429645423917760343550029533371972093181057130905249277151092528476394975) (12271422969191056274835801999471958693906147600711820755599547445352714129413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12271422969191056274835801999471958693906147600711820755599547445352714129413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61357114845955281374179009997359793469530738003559103777997737226763570647065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12271422969191056274835801999471958693906147600711820755599547445352714129413 + (5429645423917760343550029533371972093181057130905249277151092528476394975 : Int) * 5) * (61357114845955281374179009997359793469530738003559103777997737226763570647065 : Int) = (12298571196310645076553552147138818554372052886366347001985302907995096104288 : Int) * 5 * 12271422969191056274835801999471958693906147600711820755599547445352714129413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH3)) = N3.frac (12298571196310645076553552147138818554372052886366347001985302907995096104288) (61357114845955281374179009997359793469530738003559103777997737226763570647065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61357114845955281374179009997359793469530738003559103777997737226763570647065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61357114845955281374179009997359793469530738003559103777997737226763570647065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12298571196310645076553552147138818554372052886366347001985302907995096104288 : Int) * 61357114845955281374179009997359793469530738003559103777997737226763570647065 = (12298571196310645076553552147138818554372052886366347001985302907995096104288 : Int) * 61357114845955281374179009997359793469530738003559103777997737226763570647065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH3)) = q11EdgeS005G010082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 2 3 q11EdgeS005G010082E0LogH3 q11EdgeS005G010082E0LogH2 q11EdgeS005G010082E0LogH3_exact hBridge32
theorem q11EdgeS005G010082E0LogH1_exact : hsum (q11EdgeS005G010082E0LogY ^ 2) 1 5 = q11EdgeS005G010082E0LogH1 := by
  have hBridge1 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge8 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogH1 = N3.frac (66655473797149656776581736708424875097963619714793310409866425796383987817960258373834823725396743437) (199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471) := by simp only [q11EdgeS005G010082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E0LogH2 = N3.frac (12298571196310645076553552147138818554372052886366347001985302907995096104288) (61357114845955281374179009997359793469530738003559103777997737226763570647065) := by simp only [q11EdgeS005G010082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61357114845955281374179009997359793469530738003559103777997737226763570647065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66531859084820306955873500184604912044207232045717842132462467057339413424626696441962294619158466157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16751906970357670353225 : Int) * (12298571196310645076553552147138818554372052886366347001985302907995096104288 : Int) * (66531859084820306955873500184604912044207232045717842132462467057339413424626696441962294619158466157 : Int) = (41204904109783273569412174606654351252129223025156092467986246348191464444520643957509702079425760 : Int) * 5421690642711678088386889 * 61357114845955281374179009997359793469530738003559103777997737226763570647065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH2) = N3.frac (41204904109783273569412174606654351252129223025156092467986246348191464444520643957509702079425760) (66531859084820306955873500184604912044207232045717842132462467057339413424626696441962294619158466157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66531859084820306955873500184604912044207232045717842132462467057339413424626696441962294619158466157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66531859084820306955873500184604912044207232045717842132462467057339413424626696441962294619158466157 + (41204904109783273569412174606654351252129223025156092467986246348191464444520643957509702079425760 : Int) * 3) * (199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471 : Int) = (66655473797149656776581736708424875097963619714793310409866425796383987817960258373834823725396743437 : Int) * 3 * 66531859084820306955873500184604912044207232045717842132462467057339413424626696441962294619158466157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH2)) = N3.frac (66655473797149656776581736708424875097963619714793310409866425796383987817960258373834823725396743437) (199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66655473797149656776581736708424875097963619714793310409866425796383987817960258373834823725396743437 : Int) * 199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471 = (66655473797149656776581736708424875097963619714793310409866425796383987817960258373834823725396743437 : Int) * 199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH2)) = q11EdgeS005G010082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 1 4 q11EdgeS005G010082E0LogH2 q11EdgeS005G010082E0LogH1 q11EdgeS005G010082E0LogH2_exact hBridge32
theorem q11EdgeS005G010082E0LogH0_exact : hsum (q11EdgeS005G010082E0LogY ^ 2) 0 6 = q11EdgeS005G010082E0LogH0 := by
  have hBridge1 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge8 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082E0LogH0 = N3.frac (361087359941087196893986364386613265825593501232214238596980511213649368934105552125283926075486195586836088467044193125860348) (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573) := by simp only [q11EdgeS005G010082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082E0LogH1 = N3.frac (66655473797149656776581736708424875097963619714793310409866425796383987817960258373834823725396743437) (199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471) := by simp only [q11EdgeS005G010082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16751906970357670353225 : Int) * (66655473797149656776581736708424875097963619714793310409866425796383987817960258373834823725396743437 : Int) * (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 : Int) = (372202098704988129448711192559345009183847489272113541035334877386532240121248152095409463935258945965750106506125496844775 : Int) * 5421690642711678088386889 * 199595577254460920867620500553814736132621696137153526397387401172018240273880089325886883857475398471 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH1) = N3.frac (372202098704988129448711192559345009183847489272113541035334877386532240121248152095409463935258945965750106506125496844775) (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 + (372202098704988129448711192559345009183847489272113541035334877386532240121248152095409463935258945965750106506125496844775 : Int) * 1) * (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 : Int) = (361087359941087196893986364386613265825593501232214238596980511213649368934105552125283926075486195586836088467044193125860348 : Int) * 1 * 360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH1)) = N3.frac (361087359941087196893986364386613265825593501232214238596980511213649368934105552125283926075486195586836088467044193125860348) (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (361087359941087196893986364386613265825593501232214238596980511213649368934105552125283926075486195586836088467044193125860348 : Int) * 360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 = (361087359941087196893986364386613265825593501232214238596980511213649368934105552125283926075486195586836088467044193125860348 : Int) * 360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082E0LogY ^ 2) * q11EdgeS005G010082E0LogH1)) = q11EdgeS005G010082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 0 5 q11EdgeS005G010082E0LogH1 q11EdgeS005G010082E0LogH0 q11EdgeS005G010082E0LogH1_exact hBridge32
theorem q11EdgeS005G010082E0LogP0_exact : (q11EdgeS005G010082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082E0LogP0 := by
  have hBridge1 : q11EdgeS005G010082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082E0LogP1_exact : (q11EdgeS005G010082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082E0LogP1 := by
  have hBridge1 : q11EdgeS005G010082E0LogP1 = N3.frac (16751906970357670353225) (5421690642711678088386889) := by simp only [q11EdgeS005G010082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge10 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16751906970357670353225 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 1 * 5421690642711678088386889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E0LogP0 * (q11EdgeS005G010082E0LogY ^ 2)) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16751906970357670353225 : Int) * 5421690642711678088386889 = (16751906970357670353225 : Int) * 5421690642711678088386889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E0LogP0 * (q11EdgeS005G010082E0LogY ^ 2)) = q11EdgeS005G010082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 0 q11EdgeS005G010082E0LogP0 q11EdgeS005G010082E0LogP1 q11EdgeS005G010082E0LogP0_exact hBridge19
theorem q11EdgeS005G010082E0LogP2_exact : (q11EdgeS005G010082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082E0LogP2 := by
  have hBridge1 : q11EdgeS005G010082E0LogP2 = N3.frac (280626387143517901866432407038076096267900625) (29394729425267369028353775635075492591726147098321) := by simp only [q11EdgeS005G010082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E0LogP1 = N3.frac (16751906970357670353225) (5421690642711678088386889) := by simp only [q11EdgeS005G010082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge10 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge9.trans hBridge8
  have hInt11 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29394729425267369028353775635075492591726147098321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16751906970357670353225 : Int) * (16751906970357670353225 : Int) * (29394729425267369028353775635075492591726147098321 : Int) = (280626387143517901866432407038076096267900625 : Int) * 5421690642711678088386889 * 5421690642711678088386889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E0LogP1 * (q11EdgeS005G010082E0LogY ^ 2)) = N3.frac (280626387143517901866432407038076096267900625) (29394729425267369028353775635075492591726147098321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29394729425267369028353775635075492591726147098321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29394729425267369028353775635075492591726147098321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (280626387143517901866432407038076096267900625 : Int) * 29394729425267369028353775635075492591726147098321 = (280626387143517901866432407038076096267900625 : Int) * 29394729425267369028353775635075492591726147098321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E0LogP1 * (q11EdgeS005G010082E0LogY ^ 2)) = q11EdgeS005G010082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 1 q11EdgeS005G010082E0LogP1 q11EdgeS005G010082E0LogP2 q11EdgeS005G010082E0LogP1_exact hBridge19
theorem q11EdgeS005G010082E0LogP3_exact : (q11EdgeS005G010082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082E0LogP3 := by
  have hBridge1 : q11EdgeS005G010082E0LogP3 = N3.frac (4701027130855787669609942695224701778256531120581425370772948265625) (159369129470013717855010415577557905115664254554698970851942174614970313369) := by simp only [q11EdgeS005G010082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E0LogP2 = N3.frac (280626387143517901866432407038076096267900625) (29394729425267369028353775635075492591726147098321) := by simp only [q11EdgeS005G010082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge10 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge9.trans hBridge8
  have hInt11 : (29394729425267369028353775635075492591726147098321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (159369129470013717855010415577557905115664254554698970851942174614970313369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (280626387143517901866432407038076096267900625 : Int) * (16751906970357670353225 : Int) * (159369129470013717855010415577557905115664254554698970851942174614970313369 : Int) = (4701027130855787669609942695224701778256531120581425370772948265625 : Int) * 29394729425267369028353775635075492591726147098321 * 5421690642711678088386889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E0LogP2 * (q11EdgeS005G010082E0LogY ^ 2)) = N3.frac (4701027130855787669609942695224701778256531120581425370772948265625) (159369129470013717855010415577557905115664254554698970851942174614970313369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159369129470013717855010415577557905115664254554698970851942174614970313369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (159369129470013717855010415577557905115664254554698970851942174614970313369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4701027130855787669609942695224701778256531120581425370772948265625 : Int) * 159369129470013717855010415577557905115664254554698970851942174614970313369 = (4701027130855787669609942695224701778256531120581425370772948265625 : Int) * 159369129470013717855010415577557905115664254554698970851942174614970313369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E0LogP2 * (q11EdgeS005G010082E0LogY ^ 2)) = q11EdgeS005G010082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 2 q11EdgeS005G010082E0LogP2 q11EdgeS005G010082E0LogP3 q11EdgeS005G010082E0LogP2_exact hBridge19
theorem q11EdgeS005G010082E0LogP4_exact : (q11EdgeS005G010082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082E0LogP4 := by
  have hBridge1 : q11EdgeS005G010082E0LogP4 = N3.frac (78751169161223589561792354089760255237120005732664189231747749818111185903690744875390625) (864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041) := by simp only [q11EdgeS005G010082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E0LogP3 = N3.frac (4701027130855787669609942695224701778256531120581425370772948265625) (159369129470013717855010415577557905115664254554698970851942174614970313369) := by simp only [q11EdgeS005G010082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge10 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge9.trans hBridge8
  have hInt11 : (159369129470013717855010415577557905115664254554698970851942174614970313369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4701027130855787669609942695224701778256531120581425370772948265625 : Int) * (16751906970357670353225 : Int) * (864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041 : Int) = (78751169161223589561792354089760255237120005732664189231747749818111185903690744875390625 : Int) * 159369129470013717855010415577557905115664254554698970851942174614970313369 * 5421690642711678088386889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E0LogP3 * (q11EdgeS005G010082E0LogY ^ 2)) = N3.frac (78751169161223589561792354089760255237120005732664189231747749818111185903690744875390625) (864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78751169161223589561792354089760255237120005732664189231747749818111185903690744875390625 : Int) * 864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041 = (78751169161223589561792354089760255237120005732664189231747749818111185903690744875390625 : Int) * 864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E0LogP3 * (q11EdgeS005G010082E0LogY ^ 2)) = q11EdgeS005G010082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 3 q11EdgeS005G010082E0LogP3 q11EdgeS005G010082E0LogP4 q11EdgeS005G010082E0LogP3_exact hBridge19
theorem q11EdgeS005G010082E0LogP5_exact : (q11EdgeS005G010082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082E0LogP5 := by
  have hBridge1 : q11EdgeS005G010082E0LogP5 = N3.frac (1319232259595717462199385150420731519587078450605684056842830100942660466436545495167044701960900573453603515625) (4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449) := by simp only [q11EdgeS005G010082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E0LogP4 = N3.frac (78751169161223589561792354089760255237120005732664189231747749818111185903690744875390625) (864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041) := by simp only [q11EdgeS005G010082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge10 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge9.trans hBridge8
  have hInt11 : (864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78751169161223589561792354089760255237120005732664189231747749818111185903690744875390625 : Int) * (16751906970357670353225 : Int) * (4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449 : Int) = (1319232259595717462199385150420731519587078450605684056842830100942660466436545495167044701960900573453603515625 : Int) * 864050117984679311115240262137726130444249766827504443278733338407005369150996057687822008041019041 * 5421690642711678088386889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E0LogP4 * (q11EdgeS005G010082E0LogY ^ 2)) = N3.frac (1319232259595717462199385150420731519587078450605684056842830100942660466436545495167044701960900573453603515625) (4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1319232259595717462199385150420731519587078450605684056842830100942660466436545495167044701960900573453603515625 : Int) * 4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449 = (1319232259595717462199385150420731519587078450605684056842830100942660466436545495167044701960900573453603515625 : Int) * 4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E0LogP4 * (q11EdgeS005G010082E0LogY ^ 2)) = q11EdgeS005G010082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 4 q11EdgeS005G010082E0LogP4 q11EdgeS005G010082E0LogP5 q11EdgeS005G010082E0LogP4_exact hBridge19
theorem q11EdgeS005G010082E0LogP6_exact : (q11EdgeS005G010082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082E0LogP6 := by
  have hBridge1 : q11EdgeS005G010082E0LogP6 = N3.frac (22099656085042199005444006791449705447598273818611760829017202494310883458554641317712519941385562392844137863261196833832695556640625) (25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161) := by simp only [q11EdgeS005G010082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082E0LogP5 = N3.frac (1319232259595717462199385150420731519587078450605684056842830100942660466436545495167044701960900573453603515625) (4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449) := by simp only [q11EdgeS005G010082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge10 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge9.trans hBridge8
  have hInt11 : (4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1319232259595717462199385150420731519587078450605684056842830100942660466436545495167044701960900573453603515625 : Int) * (16751906970357670353225 : Int) * (25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161 : Int) = (22099656085042199005444006791449705447598273818611760829017202494310883458554641317712519941385562392844137863261196833832695556640625 : Int) * 4684612439511457256682307184338362608005320178479767857869417874496919957064731220431019696253908268063251147539455423753449 * 5421690642711678088386889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082E0LogP5 * (q11EdgeS005G010082E0LogY ^ 2)) = N3.frac (22099656085042199005444006791449705447598273818611760829017202494310883458554641317712519941385562392844137863261196833832695556640625) (25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22099656085042199005444006791449705447598273818611760829017202494310883458554641317712519941385562392844137863261196833832695556640625 : Int) * 25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161 = (22099656085042199005444006791449705447598273818611760829017202494310883458554641317712519941385562392844137863261196833832695556640625 : Int) * 25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082E0LogP5 * (q11EdgeS005G010082E0LogY ^ 2)) = q11EdgeS005G010082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0LogY ^ 2) 5 q11EdgeS005G010082E0LogP5 q11EdgeS005G010082E0LogP6 q11EdgeS005G010082E0LogP5_exact hBridge19
def q11EdgeS005G010082E0LogPositive : QI := ⟨((884484231983 : Rat) / 1099511627776), ((884484231985 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082E0LogPositive_exact : logPos q11EdgeS005G010082E0LogArgument q11EdgeS005G010082E0LogK = q11EdgeS005G010082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082E0LogArgument q11EdgeS005G010082E0LogK q11EdgeS005G010082E0LogDown q11EdgeS005G010082E0LogUp q11EdgeS005G010082E0LogY q11EdgeS005G010082E0LogH0 q11EdgeS005G010082E0LogP6 q11EdgeS005G010082E0LogPositive
    q11EdgeS005G010082E0LogDown_exact q11EdgeS005G010082E0LogUp_exact q11EdgeS005G010082E0LogY_exact q11EdgeS005G010082E0LogH0_exact q11EdgeS005G010082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E0LogDown = N3.frac (1228940785891) (1099511627776) := by simp only [q11EdgeS005G010082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082E0LogUp = N3.frac (307235196473) (274877906944) := by simp only [q11EdgeS005G010082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082E0LogY = N3.frac (129429158115) (2328452413667) := by simp only [q11EdgeS005G010082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082E0LogH0 = N3.frac (361087359941087196893986364386613265825593501232214238596980511213649368934105552125283926075486195586836088467044193125860348) (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573) := by simp only [q11EdgeS005G010082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082E0LogP6 = N3.frac (22099656085042199005444006791449705447598273818611760829017202494310883458554641317712519941385562392844137863261196833832695556640625) (25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161) := by simp only [q11EdgeS005G010082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1228940785891 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2328452413667 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2328452413667 ≤ (129429158115 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G010082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129429158115 : Int) * (361087359941087196893986364386613265825593501232214238596980511213649368934105552125283926075486195586836088467044193125860348 : Int) * (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 : Int) = (46735233003142891891793898048848973371897267284700704018922926347444954717942316522122747557292074234108423306789190838779575076700924020 : Int) * 2328452413667 * 360715157842382208764537653194053920816409653742942125055945176336262836693984303973188516611550936640870338360538067629015573 := by decide +kernel
  have hBridge21 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0) = N3.frac (46735233003142891891793898048848973371897267284700704018922926347444954717942316522122747557292074234108423306789190838779575076700924020) (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (46735233003142891891793898048848973371897267284700704018922926347444954717942316522122747557292074234108423306789190838779575076700924020 : Int) * (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 : Int) = (93470466006285783783587796097697946743794534569401408037845852694889909435884633044245495114584148468216846613578381677559150153401848040 : Int) * 1 * 839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) = N3.frac (93470466006285783783587796097697946743794534569401408037845852694889909435884633044245495114584148468216846613578381677559150153401848040) (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (59139243865764633887465395638246080406740511058419583065514634436707383638173749704115330456801602141491269716562860460942244531788194574405817561466236635310387 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129429158115 : Int) * (22099656085042199005444006791449705447598273818611760829017202494310883458554641317712519941385562392844137863261196833832695556640625 : Int) * (59139243865764633887465395638246080406740511058419583065514634436707383638173749704115330456801602141491269716562860460942244531788194574405817561466236635310387 : Int) = (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875 : Int) * 2328452413667 * 25398519428029994886122411404936207300384309288034931710839879202451703362399128215035207566156568343346615188717051152407627672282734737166060130161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) = N3.frac (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875) (59139243865764633887465395638246080406740511058419583065514634436707383638173749704115330456801602141491269716562860460942244531788194574405817561466236635310387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2328452413667 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (129429158115 : Int) * (129429158115 : Int) * (5421690642711678088386889 : Int) = (16751906970357670353225 : Int) * 2328452413667 * 2328452413667 := by decide +kernel
  have hBridge36 : (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) = N3.frac (16751906970357670353225) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G010082E0LogY ^ 2) = (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogY) := pow_two q11EdgeS005G010082E0LogY
  have hBridge38 : (q11EdgeS005G010082E0LogY ^ 2) = N3.frac (16751906970357670353225) (5421690642711678088386889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5421690642711678088386889 - (16751906970357670353225 : Int) * 1) * (5421690642711678088386889 : Int) = (5404938735741320418033664 : Int) * 1 * 5421690642711678088386889 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2)) = N3.frac (5404938735741320418033664) (5421690642711678088386889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (59139243865764633887465395638246080406740511058419583065514634436707383638173749704115330456801602141491269716562860460942244531788194574405817561466236635310387 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5421690642711678088386889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (58956515787601715144585144603618968510542965078573601467111952383216744122096833827427537791551955507606347962029432999731241319683038742355414411981826096627712 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5404938735741320418033664 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875 : Int) * 5421690642711678088386889 * (58956515787601715144585144603618968510542965078573601467111952383216744122096833827427537791551955507606347962029432999731241319683038742355414411981826096627712 : Int) = (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875 : Int) * 59139243865764633887465395638246080406740511058419583065514634436707383638173749704115330456801602141491269716562860460942244531788194574405817561466236635310387 * (5404938735741320418033664 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))) = N3.frac (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875) (58956515787601715144585144603618968510542965078573601467111952383216744122096833827427537791551955507606347962029432999731241319683038742355414411981826096627712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (58956515787601715144585144603618968510542965078573601467111952383216744122096833827427537791551955507606347962029432999731241319683038742355414411981826096627712 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875 : Int) * (29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856 : Int) = (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875 : Int) * 1 * 58956515787601715144585144603618968510542965078573601467111952383216744122096833827427537791551955507606347962029432999731241319683038742355414411981826096627712 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2)))) = N3.frac (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875) (29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G010082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G010082E0LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G010082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((307235196473 : Int) * 1099511627776 - (1228940785891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G010082E0LogUp - q11EdgeS005G010082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1228940785891 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1228940785891 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1228940785891 : Int) = (1 : Int) * 1099511627776 * (1228940785891 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G010082E0LogUp - q11EdgeS005G010082E0LogDown) / q11EdgeS005G010082E0LogDown) = N3.frac (1) (1228940785891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((93470466006285783783587796097697946743794534569401408037845852694889909435884633044245495114584148468216846613578381677559150153401848040 : Int) * 29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856 - (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875 : Int) * 839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191) * (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) = (36085867311797565049499136389412723808984970675054580723143637100873883946129423472093928485144319798890092435025020612726523483560933771624304682053652249246415 : Int) * 839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 * 29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) = N3.frac (36085867311797565049499136389412723808984970675054580723143637100873883946129423472093928485144319798890092435025020612726523483560933771624304682053652249246415) (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G010082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((36085867311797565049499136389412723808984970675054580723143637100873883946129423472093928485144319798890092435025020612726523483560933771624304682053652249246415 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416) * (154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 : Int) = (124381233276259776423969597048417108576394173035704755020838890796491839688299602828061344689871635090207649764667169396112805591437529732416294085019704556280724738502393936411 : Int) * 324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) + ((q11EdgeS005G010082E0LogK : Rat) * L2.lo)) = N3.frac (124381233276259776423969597048417108576394173035704755020838890796491839688299602828061344689871635090207649764667169396112805591437529732416294085019704556280724738502393936411) (154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((93470466006285783783587796097697946743794534569401408037845852694889909435884633044245495114584148468216846613578381677559150153401848040 : Int) * 29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856 + (2860339881718048661522908100789677756447373829070166422137430981691135723122606720477325693608682487121621664054891694550269334657097391357421875 : Int) * 839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191) * (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) = (36085867311797627976976534186483277312963188047965222565367876644535170969611020677079837182492170300055351826039737288403132691178213877549667138196262112527665 : Int) * 839908079924367737946926380654998623857513953438793311852405703248197134118620007245383819558173102673749128515181843235617390874981036191 * 29478257893800857572292572301809484255271482539286800733555976191608372061048416913713768895775977753803173981014716499865620659841519371177707205990913048313856 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) = N3.frac (36085867311797627976976534186483277312963188047965222565367876644535170969611020677079837182492170300055351826039737288403132691178213877549667138196262112527665) (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1228940785891 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((36085867311797627976976534186483277312963188047965222565367876644535170969611020677079837182492170300055351826039737288403132691178213877549667138196262112527665 : Int) * 1228940785891 + (1 : Int) * 324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416) * (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) = (36085867312061481891302207408916889892703191971961969741149053989420902566365298174643294917131362550713723018395621369019815264430966372447176980486404277339441 : Int) * 324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 * 1228940785891 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) + ((q11EdgeS005G010082E0LogUp - q11EdgeS005G010082E0LogDown) / q11EdgeS005G010082E0LogDown)) = N3.frac (36085867312061481891302207408916889892703191971961969741149053989420902566365298174643294917131362550713723018395621369019815264430966372447176980486404277339441) (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G010082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((36085867312061481891302207408916889892703191971961969741149053989420902566365298174643294917131362550713723018395621369019815264430966372447176980486404277339441 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416) * (154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 : Int) = (124381233276385621780971536753472333718402687245560451386583196977674306876326503329625875312667968087469880657432279655924744208505436342104764031733633132357223141701542135269 : Int) * 324260836831809433295218295319904326807986307932154808069115738107692092671532586050851457853535755291834913791161881498521827258256713082954779265900043531452416 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) + ((q11EdgeS005G010082E0LogUp - q11EdgeS005G010082E0LogDown) / q11EdgeS005G010082E0LogDown)) + ((q11EdgeS005G010082E0LogK : Rat) * L2.hi)) = N3.frac (124381233276385621780971536753472333718402687245560451386583196977674306876326503329625875312667968087469880657432279655924744208505436342104764031733633132357223141701542135269) (154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (884484231983 : Int) * 154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 ≤ (124381233276259776423969597048417108576394173035704755020838890796491839688299602828061344689871635090207649764667169396112805591437529732416294085019704556280724738502393936411 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (124381233276259776423969597048417108576394173035704755020838890796491839688299602828061344689871635090207649764667169396112805591437529732416294085019704556280724738502393936411 : Int) * 1099511627776 < ((884484231983 : Int)+1) * 154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) + ((q11EdgeS005G010082E0LogK : Rat) * L2.lo))) = N3.frac (884484231983) 1099511627776 := root129_rdn_cert (884484231983 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((884484231985 : Int)-1) * 154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 < (124381233276385621780971536753472333718402687245560451386583196977674306876326503329625875312667968087469880657432279655924744208505436342104764031733633132357223141701542135269 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (124381233276385621780971536753472333718402687245560451386583196977674306876326503329625875312667968087469880657432279655924744208505436342104764031733633132357223141701542135269 : Int) * 1099511627776 ≤ (884484231985 : Int) * 154619615951447216651543758068039096263878969160153774294431561521383329711691182160783509184615972181241471191006603955517686490181309262730970032644292608000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) + ((q11EdgeS005G010082E0LogUp - q11EdgeS005G010082E0LogDown) / q11EdgeS005G010082E0LogDown)) + ((q11EdgeS005G010082E0LogK : Rat) * L2.hi))) = N3.frac (884484231985) 1099511627776 := root129_rup_cert (884484231985 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G010082E0LogPositive.lo = N3.frac (884484231983) (1099511627776) := by simp only [q11EdgeS005G010082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G010082E0LogPositive.hi = N3.frac (884484231985) (1099511627776) := by simp only [q11EdgeS005G010082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (884484231983 : Int) * 1099511627776 = (884484231983 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) + ((q11EdgeS005G010082E0LogK : Rat) * L2.lo))) = q11EdgeS005G010082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (884484231985 : Int) * 1099511627776 = (884484231985 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082E0LogY * q11EdgeS005G010082E0LogP6) / ((1 : Rat) - (q11EdgeS005G010082E0LogY ^ 2))))) + ((q11EdgeS005G010082E0LogUp - q11EdgeS005G010082E0LogDown) / q11EdgeS005G010082E0LogDown)) + ((q11EdgeS005G010082E0LogK : Rat) * L2.hi))) = q11EdgeS005G010082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G010082E0LogValue : QI := ⟨((884484231983 : Rat) / 1099511627776), ((884484231985 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082E0LogValue_exact : logI q11EdgeS005G010082E0LogArgument = q11EdgeS005G010082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082E0LogArgument q11EdgeS005G010082E0LogK q11EdgeS005G010082E0LogPositive q11EdgeS005G010082E0LogValue q11EdgeS005G010082E0LogK_exact q11EdgeS005G010082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E0LogArgument = N3.frac (290254166733263198636584735138552897123720961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (290254166733263198636584735138552897123720961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082E0LogPositive.lo = N3.frac (884484231983) (1099511627776) := by simp only [q11EdgeS005G010082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082E0LogPositive.hi = N3.frac (884484231985) (1099511627776) := by simp only [q11EdgeS005G010082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082E0LogValue.lo = N3.frac (884484231983) (1099511627776) := by simp only [q11EdgeS005G010082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082E0LogValue.hi = N3.frac (884484231985) (1099511627776) := by simp only [q11EdgeS005G010082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (884484231983 : Int) * 1099511627776 = (884484231983 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082E0LogPositive.lo = q11EdgeS005G010082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (884484231985 : Int) * 1099511627776 = (884484231985 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082E0LogPositive.hi = q11EdgeS005G010082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082E0AtanMagnitude : Rat := ((11071493311381885841281 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082E0AtanReduced : Rat := ((11071493311381885841281 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082E0AtanRatio : Rat := ((5439019397077543365124 : Rat) / 85010418398745657523843)
def q11EdgeS005G010082E0AtanDown : Rat := ((70347437213 : Rat) / 1099511627776)
def q11EdgeS005G010082E0AtanUp : Rat := ((35173718607 : Rat) / 549755813888)
def q11EdgeS005G010082E0AtanIndex : Nat := 3
theorem q11EdgeS005G010082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082E0AtanArgument = q11EdgeS005G010082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082E0AtanArgument = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12948984616150000000000 ≤ (11071493311381885841281 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082E0AtanMagnitude = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11071493311381885841281 : Int) * 12948984616150000000000 = (11071493311381885841281 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082E0AtanArgument = q11EdgeS005G010082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082E0AtanMagnitude = q11EdgeS005G010082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G010082E0AtanMagnitude = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (11071493311381885841281 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082E0AtanReduced = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11071493311381885841281 : Int) * 12948984616150000000000 = (11071493311381885841281 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082E0AtanMagnitude = q11EdgeS005G010082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082E0AtanIndex_exact : atIdx q11EdgeS005G010082E0AtanReduced = q11EdgeS005G010082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G010082E0AtanReduced = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 12948984616150000000000 ≤ (11071493311381885841281 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 12948984616150000000000 ≤ (11071493311381885841281 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 12948984616150000000000 ≤ (11071493311381885841281 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G010082E0AtanIndex]
theorem q11EdgeS005G010082E0AtanRatio_exact : (q11EdgeS005G010082E0AtanReduced - (q11EdgeS005G010082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082E0AtanReduced * ((q11EdgeS005G010082E0AtanIndex : Rat) / 4)) = q11EdgeS005G010082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G010082E0AtanReduced = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G010082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G010082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G010082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((11071493311381885841281 : Int) * 4 - (3 : Int) * 12948984616150000000000) * (12948984616150000000000 : Int) = (1359754849269385841281 : Int) * 12948984616150000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082E0AtanReduced - ((q11EdgeS005G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1359754849269385841281) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11071493311381885841281 : Int) * (3 : Int) * (51795938464600000000000 : Int) = (33214479934145657523843 : Int) * 12948984616150000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082E0AtanReduced * ((q11EdgeS005G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (33214479934145657523843) (51795938464600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 51795938464600000000000 + (33214479934145657523843 : Int) * 1) * (51795938464600000000000 : Int) = (85010418398745657523843 : Int) * 1 * 51795938464600000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082E0AtanReduced * ((q11EdgeS005G010082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (85010418398745657523843) (51795938464600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85010418398745657523843 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (85010418398745657523843 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1359754849269385841281 : Int) * 51795938464600000000000 * (85010418398745657523843 : Int) = (5439019397077543365124 : Int) * 12948984616150000000000 * (85010418398745657523843 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082E0AtanReduced - ((q11EdgeS005G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082E0AtanReduced * ((q11EdgeS005G010082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5439019397077543365124) (85010418398745657523843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082E0AtanRatio = N3.frac (5439019397077543365124) (85010418398745657523843) := by simp only [q11EdgeS005G010082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (85010418398745657523843 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (85010418398745657523843 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5439019397077543365124 : Int) * 85010418398745657523843 = (5439019397077543365124 : Int) * 85010418398745657523843 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082E0AtanReduced - ((q11EdgeS005G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082E0AtanReduced * ((q11EdgeS005G010082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082E0AtanDown_exact : rdn q11EdgeS005G010082E0AtanRatio = q11EdgeS005G010082E0AtanDown := by
  have hBridge1 : q11EdgeS005G010082E0AtanRatio = N3.frac (5439019397077543365124) (85010418398745657523843) := by simp only [q11EdgeS005G010082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (85010418398745657523843 : Nat) := by decide +kernel
  have hInt3 : (70347437213 : Int) * 85010418398745657523843 ≤ (5439019397077543365124 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5439019397077543365124 : Int) * 1099511627776 < ((70347437213 : Int)+1) * 85010418398745657523843 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082E0AtanRatio) = N3.frac (70347437213) 1099511627776 := root129_rdn_cert (70347437213 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (70347437213 : Int) * 1099511627776 = (70347437213 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082E0AtanRatio) = q11EdgeS005G010082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082E0AtanUp_exact : rup q11EdgeS005G010082E0AtanRatio = q11EdgeS005G010082E0AtanUp := by
  have hBridge1 : q11EdgeS005G010082E0AtanRatio = N3.frac (5439019397077543365124) (85010418398745657523843) := by simp only [q11EdgeS005G010082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (85010418398745657523843 : Nat) := by decide +kernel
  have hInt3 : ((70347437214 : Int)-1) * 85010418398745657523843 < (5439019397077543365124 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5439019397077543365124 : Int) * 1099511627776 ≤ (70347437214 : Int) * 85010418398745657523843 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082E0AtanRatio) = N3.frac (70347437214) 1099511627776 := root129_rup_cert (70347437214 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082E0AtanUp = N3.frac (35173718607) (549755813888) := by simp only [q11EdgeS005G010082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (70347437214 : Int) * 549755813888 = (35173718607 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082E0AtanRatio) = q11EdgeS005G010082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082E0AtanH0 : Rat := ((8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G010082E0AtanH1 : Rat := ((2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G010082E0AtanH2 : Rat := ((1220856227658876894295570791138293435994580984372931378523490175118123534013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G010082E0AtanH3 : Rat := ((144229538154303677639735751193011413764600109748079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G010082E0AtanH4 : Rat := ((13253645158458988126901615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G010082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082E0AtanP1 : Rat := ((4948761922436977207369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G010082E0AtanP2 : Rat := ((24490244564962126413410159086196010027902161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G010082E0AtanP3 : Rat := ((121196389774253705244615605759113053563872325317656448083340224409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G010082E0AtanP4 : Rat := ((599772078851656972428723617761555580398531253870309826139577775637407897933750588469921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G010082E0AtanP5 : Rat := ((2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G010082E0AtanP6 : Rat := ((14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G010082E0AtanH6_exact : hsum (-q11EdgeS005G010082E0AtanDown ^ 2) 6 0 = q11EdgeS005G010082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge8 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (-4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082E0AtanH5_exact : hsum (-q11EdgeS005G010082E0AtanDown ^ 2) 5 1 = q11EdgeS005G010082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge8 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (-4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4948761922436977207369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH6)) = q11EdgeS005G010082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E0AtanDown ^ 2) 5 0 q11EdgeS005G010082E0AtanH6 q11EdgeS005G010082E0AtanH5 q11EdgeS005G010082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_edb20cfae9bce34c : q11EdgeS005G010082E0AtanH4 = N3.frac (13253645158458988126901615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanH4_exact : hsum (-q11EdgeS005G010082E0AtanDown ^ 2) 4 2 = q11EdgeS005G010082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge8 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (-4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E0AtanH4 = N3.frac (13253645158458988126901615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edb20cfae9bce34c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4948761922436977207369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4948761922436977207369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH5) = N3.frac (-4948761922436977207369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4948761922436977207369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253645158458988126901615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH5)) = N3.frac (13253645158458988126901615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253645158458988126901615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253645158458988126901615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH5)) = q11EdgeS005G010082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E0AtanDown ^ 2) 4 1 q11EdgeS005G010082E0AtanH5 q11EdgeS005G010082E0AtanH4 q11EdgeS005G010082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b747581d55f96a8 : q11EdgeS005G010082E0AtanH3 = N3.frac (144229538154303677639735751193011413764600109748079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanH3_exact : hsum (-q11EdgeS005G010082E0AtanDown ^ 2) 3 3 = q11EdgeS005G010082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge8 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (-4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E0AtanH3 = N3.frac (144229538154303677639735751193011413764600109748079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b747581d55f96a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E0AtanH4 = N3.frac (13253645158458988126901615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edb20cfae9bce34c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4948761922436977207369 : Int) * (13253645158458988126901615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-65589134493673037489863892271515025905316000935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH4) = N3.frac (-65589134493673037489863892271515025905316000935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-65589134493673037489863892271515025905316000935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144229538154303677639735751193011413764600109748079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH4)) = N3.frac (144229538154303677639735751193011413764600109748079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144229538154303677639735751193011413764600109748079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144229538154303677639735751193011413764600109748079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH4)) = q11EdgeS005G010082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E0AtanDown ^ 2) 3 2 q11EdgeS005G010082E0AtanH4 q11EdgeS005G010082E0AtanH3 q11EdgeS005G010082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a63239d89dee005e : q11EdgeS005G010082E0AtanH2 = N3.frac (1220856227658876894295570791138293435994580984372931378523490175118123534013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanH2_exact : hsum (-q11EdgeS005G010082E0AtanDown ^ 2) 2 4 = q11EdgeS005G010082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge8 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (-4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E0AtanH2 = N3.frac (1220856227658876894295570791138293435994580984372931378523490175118123534013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a63239d89dee005e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E0AtanH3 = N3.frac (144229538154303677639735751193011413764600109748079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b747581d55f96a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4948761922436977207369 : Int) * (144229538154303677639735751193011413764600109748079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-713757646508689221130875375309819094773071232374511890956584475532394151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH3) = N3.frac (-713757646508689221130875375309819094773071232374511890956584475532394151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-713757646508689221130875375309819094773071232374511890956584475532394151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220856227658876894295570791138293435994580984372931378523490175118123534013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH3)) = N3.frac (1220856227658876894295570791138293435994580984372931378523490175118123534013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220856227658876894295570791138293435994580984372931378523490175118123534013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220856227658876894295570791138293435994580984372931378523490175118123534013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH3)) = q11EdgeS005G010082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E0AtanDown ^ 2) 2 3 q11EdgeS005G010082E0AtanH3 q11EdgeS005G010082E0AtanH2 q11EdgeS005G010082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7b838fe75799da72 : q11EdgeS005G010082E0AtanH1 = N3.frac (2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanH1_exact : hsum (-q11EdgeS005G010082E0AtanDown ^ 2) 1 5 = q11EdgeS005G010082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge8 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (-4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E0AtanH1 = N3.frac (2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7b838fe75799da72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E0AtanH2 = N3.frac (1220856227658876894295570791138293435994580984372931378523490175118123534013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a63239d89dee005e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4948761922436977207369 : Int) * (1220856227658876894295570791138293435994580984372931378523490175118123534013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6041726812208299524736967866472839922889984012147415397124611344589147796505832644578557825741797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH2) = N3.frac (-6041726812208299524736967866472839922889984012147415397124611344589147796505832644578557825741797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6041726812208299524736967866472839922889984012147415397124611344589147796505832644578557825741797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH2)) = N3.frac (2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH2)) = q11EdgeS005G010082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E0AtanDown ^ 2) 1 4 q11EdgeS005G010082E0AtanH2 q11EdgeS005G010082E0AtanH1 q11EdgeS005G010082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6c75a192dba1aa3 : q11EdgeS005G010082E0AtanH0 = N3.frac (8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanH0_exact : hsum (-q11EdgeS005G010082E0AtanDown ^ 2) 0 6 = q11EdgeS005G010082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge8 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (-4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082E0AtanH0 = N3.frac (8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6c75a192dba1aa3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082E0AtanH1 = N3.frac (2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7b838fe75799da72
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4948761922436977207369 : Int) * (2461023299676442845641513102759359852443233739309786533891708445690074635480134002631942652586003483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12179018395668986363682697301363761095806021191988726351874959104708367197464117757975695180953295263112164294097847266227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH1) = N3.frac (-12179018395668986363682697301363761095806021191988726351874959104708367197464117757975695180953295263112164294097847266227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12179018395668986363682697301363761095806021191988726351874959104708367197464117757975695180953295263112164294097847266227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH1)) = N3.frac (8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082E0AtanDown ^ 2)) * q11EdgeS005G010082E0AtanH1)) = q11EdgeS005G010082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082E0AtanDown ^ 2) 0 5 q11EdgeS005G010082E0AtanH1 q11EdgeS005G010082E0AtanH0 q11EdgeS005G010082E0AtanH1_exact hBridge33
theorem q11EdgeS005G010082E0AtanP0_exact : (q11EdgeS005G010082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G010082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_93e0720afb7bca53 : q11EdgeS005G010082E0AtanP1 = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanP1_exact : (q11EdgeS005G010082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G010082E0AtanP1 = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93e0720afb7bca53
  have hBridge2 : q11EdgeS005G010082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge10 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4948761922436977207369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E0AtanP0 * (q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4948761922436977207369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4948761922436977207369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E0AtanP0 * (q11EdgeS005G010082E0AtanDown ^ 2)) = q11EdgeS005G010082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0AtanDown ^ 2) 0 q11EdgeS005G010082E0AtanP0 q11EdgeS005G010082E0AtanP1 q11EdgeS005G010082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8448b2d271e81c4d : q11EdgeS005G010082E0AtanP2 = N3.frac (24490244564962126413410159086196010027902161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanP2_exact : (q11EdgeS005G010082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G010082E0AtanP2 = N3.frac (24490244564962126413410159086196010027902161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8448b2d271e81c4d
  have hBridge2 : q11EdgeS005G010082E0AtanP1 = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93e0720afb7bca53
  have hBridge3 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge10 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4948761922436977207369 : Int) * (4948761922436977207369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24490244564962126413410159086196010027902161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E0AtanP1 * (q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (24490244564962126413410159086196010027902161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24490244564962126413410159086196010027902161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24490244564962126413410159086196010027902161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E0AtanP1 * (q11EdgeS005G010082E0AtanDown ^ 2)) = q11EdgeS005G010082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0AtanDown ^ 2) 1 q11EdgeS005G010082E0AtanP1 q11EdgeS005G010082E0AtanP2 q11EdgeS005G010082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0db8b9dc2fb8d6a4 : q11EdgeS005G010082E0AtanP3 = N3.frac (121196389774253705244615605759113053563872325317656448083340224409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanP3_exact : (q11EdgeS005G010082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G010082E0AtanP3 = N3.frac (121196389774253705244615605759113053563872325317656448083340224409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0db8b9dc2fb8d6a4
  have hBridge2 : q11EdgeS005G010082E0AtanP2 = N3.frac (24490244564962126413410159086196010027902161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8448b2d271e81c4d
  have hBridge3 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge10 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24490244564962126413410159086196010027902161 : Int) * (4948761922436977207369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (121196389774253705244615605759113053563872325317656448083340224409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E0AtanP2 * (q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (121196389774253705244615605759113053563872325317656448083340224409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121196389774253705244615605759113053563872325317656448083340224409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (121196389774253705244615605759113053563872325317656448083340224409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E0AtanP2 * (q11EdgeS005G010082E0AtanDown ^ 2)) = q11EdgeS005G010082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0AtanDown ^ 2) 2 q11EdgeS005G010082E0AtanP2 q11EdgeS005G010082E0AtanP3 q11EdgeS005G010082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_81e86dda87605304 : q11EdgeS005G010082E0AtanP4 = N3.frac (599772078851656972428723617761555580398531253870309826139577775637407897933750588469921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanP4_exact : (q11EdgeS005G010082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G010082E0AtanP4 = N3.frac (599772078851656972428723617761555580398531253870309826139577775637407897933750588469921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81e86dda87605304
  have hBridge2 : q11EdgeS005G010082E0AtanP3 = N3.frac (121196389774253705244615605759113053563872325317656448083340224409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0db8b9dc2fb8d6a4
  have hBridge3 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge10 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121196389774253705244615605759113053563872325317656448083340224409 : Int) * (4948761922436977207369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (599772078851656972428723617761555580398531253870309826139577775637407897933750588469921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E0AtanP3 * (q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (599772078851656972428723617761555580398531253870309826139577775637407897933750588469921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (599772078851656972428723617761555580398531253870309826139577775637407897933750588469921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (599772078851656972428723617761555580398531253870309826139577775637407897933750588469921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E0AtanP3 * (q11EdgeS005G010082E0AtanDown ^ 2)) = q11EdgeS005G010082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0AtanDown ^ 2) 3 q11EdgeS005G010082E0AtanP3 q11EdgeS005G010082E0AtanP4 q11EdgeS005G010082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0a65d0af01bd94f1 : q11EdgeS005G010082E0AtanP5 = N3.frac (2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanP5_exact : (q11EdgeS005G010082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G010082E0AtanP5 = N3.frac (2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a65d0af01bd94f1
  have hBridge2 : q11EdgeS005G010082E0AtanP4 = N3.frac (599772078851656972428723617761555580398531253870309826139577775637407897933750588469921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81e86dda87605304
  have hBridge3 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge10 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (599772078851656972428723617761555580398531253870309826139577775637407897933750588469921 : Int) * (4948761922436977207369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E0AtanP4 * (q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E0AtanP4 * (q11EdgeS005G010082E0AtanDown ^ 2)) = q11EdgeS005G010082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0AtanDown ^ 2) 4 q11EdgeS005G010082E0AtanP4 q11EdgeS005G010082E0AtanP5 q11EdgeS005G010082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08bcaff9292aa307 : q11EdgeS005G010082E0AtanP6 = N3.frac (14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanP6_exact : (q11EdgeS005G010082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G010082E0AtanP6 = N3.frac (14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08bcaff9292aa307
  have hBridge2 : q11EdgeS005G010082E0AtanP5 = N3.frac (2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a65d0af01bd94f1
  have hBridge3 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70347437213 : Int) * (70347437213 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948761922436977207369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082E0AtanDown ^ 2) = (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanDown) := pow_two q11EdgeS005G010082E0AtanDown
  have hBridge10 : (q11EdgeS005G010082E0AtanDown ^ 2) = N3.frac (4948761922436977207369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2968129225961948239835568026870710207653440218332132537327496713961136098479418738034072204669908449236047849 : Int) * (4948761922436977207369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082E0AtanP5 * (q11EdgeS005G010082E0AtanDown ^ 2)) = N3.frac (14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082E0AtanP5 * (q11EdgeS005G010082E0AtanDown ^ 2)) = q11EdgeS005G010082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082E0AtanDown ^ 2) 5 q11EdgeS005G010082E0AtanP5 q11EdgeS005G010082E0AtanP6 q11EdgeS005G010082E0AtanP5_exact hBridge19
def q11EdgeS005G010082E0AtanSeries : QI := ⟨((9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227 : Rat) / (45045 * 2 ^ 520)), ((9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G010082E0AtanShifted : QI := ⟨((10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G010082E0AtanPositive : QI := ⟨((10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G010082E0AtanValue : QI := ⟨((388894317173 : Rat) / 549755813888), ((194447158587 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_796f054d50d84cba : q11EdgeS005G010082E0AtanSeries.lo = N3.frac (9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb55871a9274130a : q11EdgeS005G010082E0AtanSeries.hi = N3.frac (9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanSeries_exact : atser q11EdgeS005G010082E0AtanRatio = q11EdgeS005G010082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082E0AtanRatio q11EdgeS005G010082E0AtanDown q11EdgeS005G010082E0AtanUp q11EdgeS005G010082E0AtanH0 q11EdgeS005G010082E0AtanP6 q11EdgeS005G010082E0AtanSeries
    q11EdgeS005G010082E0AtanDown_exact q11EdgeS005G010082E0AtanUp_exact q11EdgeS005G010082E0AtanH0_exact q11EdgeS005G010082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E0AtanDown = N3.frac (70347437213) (1099511627776) := by simp only [q11EdgeS005G010082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082E0AtanUp = N3.frac (35173718607) (549755813888) := by simp only [q11EdgeS005G010082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082E0AtanH0 = N3.frac (8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6c75a192dba1aa3
  have hBridge7 : q11EdgeS005G010082E0AtanP6 = N3.frac (14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08bcaff9292aa307
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70347437213 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (70347437213 : Int) * (8935316809175469276794077233689072383456624550961270745606359711308635643090890621633745453934724290662292326591472217281613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (628576638211734827249081866127214747859427155507662312571237085404777051967030305257630447802697200837831571631545282106452164056864569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanH0) = N3.frac (628576638211734827249081866127214747859427155507662312571237085404777051967030305257630447802697200837831571631545282106452164056864569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70347437213 : Int) * (14688564894312828090504346307120315048871846423347506246955924296710745776656850997788382232537532569972985179517271468542479399281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1033302896651747654877217183343754777737291242749817312987857156841240370945772746613214620964278838132117104022270788282368374164266104843853 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanP6) = N3.frac (1033302896651747654877217183343754777737291242749817312987857156841240370945772746613214620964278838132117104022270788282368374164266104843853) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1033302896651747654877217183343754777737291242749817312987857156841240370945772746613214620964278838132117104022270788282368374164266104843853 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1033302896651747654877217183343754777737291242749817312987857156841240370945772746613214620964278838132117104022270788282368374164266104843853 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanP6) / (13 : Rat)) = N3.frac (1033302896651747654877217183343754777737291242749817312987857156841240370945772746613214620964278838132117104022270788282368374164266104843853) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((628576638211734827249081866127214747859427155507662312571237085404777051967030305257630447802697200837831571631545282106452164056864569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1033302896651747654877217183343754777737291242749817312987857156841240370945772746613214620964278838132117104022270788282368374164266104843853 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanH0) - ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanP6) / (13 : Rat))) = N3.frac (9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((628576638211734827249081866127214747859427155507662312571237085404777051967030305257630447802697200837831571631545282106452164056864569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1033302896651747654877217183343754777737291242749817312987857156841240370945772746613214620964278838132117104022270788282368374164266104843853 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9878732858029490484140089404966510092787165205860767918056071683813635769363017637713008729165682124188987237367192060249814637357386432282366214413686482366517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanH0) + ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanP6) / (13 : Rat))) = N3.frac (9878732858029490484140089404966510092787165205860767918056071683813635769363017637713008729165682124188987237367192060249814637357386432282366214413686482366517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((35173718607 : Int) * 1099511627776 - (70347437213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082E0AtanUp - q11EdgeS005G010082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9878732858029490484140089404966510092787165205860767918056071683813635769363017637713008729165682124188987237367192060249814637357386432282366214413686482366517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanH0) + ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G010082E0AtanUp - q11EdgeS005G010082E0AtanDown)) = N3.frac (9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082E0AtanSeries.lo = N3.frac (9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_796f054d50d84cba
  have hBridge52 : q11EdgeS005G010082E0AtanSeries.hi = N3.frac (9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb55871a9274130a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanH0) - ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanP6) / (13 : Rat))) = q11EdgeS005G010082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanH0) + ((q11EdgeS005G010082E0AtanDown * q11EdgeS005G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G010082E0AtanUp - q11EdgeS005G010082E0AtanDown)) = q11EdgeS005G010082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f36452267dfe1d30 : q11EdgeS005G010082E0AtanShifted.lo = N3.frac (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50a886eda0e14c38 : q11EdgeS005G010082E0AtanShifted.hi = N3.frac (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanShifted_exact : atanS q11EdgeS005G010082E0AtanReduced = q11EdgeS005G010082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082E0AtanReduced q11EdgeS005G010082E0AtanRatio q11EdgeS005G010082E0AtanIndex q11EdgeS005G010082E0AtanSeries q11EdgeS005G010082E0AtanShifted
    q11EdgeS005G010082E0AtanIndex_exact q11EdgeS005G010082E0AtanRatio_exact q11EdgeS005G010082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082E0AtanSeries.lo = N3.frac (9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_796f054d50d84cba
  have hBridge9 : q11EdgeS005G010082E0AtanSeries.hi = N3.frac (9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb55871a9274130a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9878732858029483323351015608355261793672084633640158198627759427579656763512920727917238074960548094611663954914843804678283763020823635469533256049579914465227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G010082E0AtanSeries.lo) = N3.frac (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9878732858170109647589073275029094140003198382103213521392415309304086494609342507688145071524001312601482233208086464362178398685711886346839755225308323344437 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G010082E0AtanSeries.hi) = N3.frac (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082E0AtanShifted.lo = N3.frac (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f36452267dfe1d30
  have hBridge21 : q11EdgeS005G010082E0AtanShifted.hi = N3.frac (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50a886eda0e14c38
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G010082E0AtanSeries.lo) = q11EdgeS005G010082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G010082E0AtanSeries.hi) = q11EdgeS005G010082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dc12110136080165 : q11EdgeS005G010082E0AtanPositive.lo = N3.frac (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_832328a09713a3c7 : q11EdgeS005G010082E0AtanPositive.hi = N3.frac (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082E0AtanPositive_exact : atanP q11EdgeS005G010082E0AtanMagnitude = q11EdgeS005G010082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082E0AtanMagnitude q11EdgeS005G010082E0AtanReduced q11EdgeS005G010082E0AtanShifted q11EdgeS005G010082E0AtanPositive
    q11EdgeS005G010082E0AtanReduced_exact q11EdgeS005G010082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E0AtanMagnitude = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (11071493311381885841281 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082E0AtanShifted.lo = N3.frac (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f36452267dfe1d30
  have hBridge10 : q11EdgeS005G010082E0AtanShifted.hi = N3.frac (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50a886eda0e14c38
  have hBridge11 : q11EdgeS005G010082E0AtanPositive.lo = N3.frac (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc12110136080165
  have hBridge12 : q11EdgeS005G010082E0AtanPositive.hi = N3.frac (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_832328a09713a3c7
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082E0AtanShifted.lo = q11EdgeS005G010082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082E0AtanShifted.hi = q11EdgeS005G010082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082E0AtanValue_exact : atanI q11EdgeS005G010082E0AtanArgument = q11EdgeS005G010082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082E0AtanArgument q11EdgeS005G010082E0AtanMagnitude q11EdgeS005G010082E0AtanPositive q11EdgeS005G010082E0AtanValue
    q11EdgeS005G010082E0AtanMagnitude_exact q11EdgeS005G010082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E0AtanArgument = N3.frac (11071493311381885841281) (12948984616150000000000) := by simp only [q11EdgeS005G010082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12948984616150000000000 ≤ (11071493311381885841281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082E0AtanPositive.lo = N3.frac (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc12110136080165
  have hBridge10 : q11EdgeS005G010082E0AtanPositive.hi = N3.frac (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_832328a09713a3c7
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (777788634346 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10666232090701656911924271523991795946960905855866234786052942355406528390699908228614591716625216226954545476268641554201542536727192092354959263138076178551779390051355459584 rfl
  have hInt13 : (10430525503345856156667372010233684862626991415703415068811703585992296801914353587627295181877196964135806411908490750089822635126027586906907463467693748813659926427637200859 : Int) * 1099511627776 < ((777788634346 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4078755902566514141550141465368124434198958240534750558174543612182506295204948303857098414256819048931623592383952785659476595383748660653759089388268013448220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G010082E0AtanPositive.lo) = N3.frac (777788634346) 1099511627776 := root129_rdn_cert (777788634346 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((777788634348 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10666982970070327197483763658377325122937915798415270560845806138275532900764927084702627425914045065473879012511452356594065557474498614872679375863693567857545094519718936575 rfl
  have hInt17 : (10430525503359267328045762329292496432187690269120846518844949315273904174882980428507728588031021477230112273171769737010977686532716551607839735344072001509647503727917451301 : Int) * 1099511627776 ≤ (777788634348 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4078005023197843855990649330982595258221948297985714783381679829313501785139929447769062704967990210412290056141141983266953574636442138136038976662650624142454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G010082E0AtanPositive.hi) = N3.frac (777788634348) 1099511627776 := root129_rup_cert (777788634348 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082E0AtanValue.lo = N3.frac (388894317173) (549755813888) := by simp only [q11EdgeS005G010082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082E0AtanValue.hi = N3.frac (194447158587) (274877906944) := by simp only [q11EdgeS005G010082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (777788634346 : Int) * 549755813888 = (388894317173 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082E0AtanPositive.lo) = q11EdgeS005G010082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (777788634348 : Int) * 274877906944 = (194447158587 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082E0AtanPositive.hi) = q11EdgeS005G010082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082E0 : EV := ⟨⟨((61313174379 : Rat) / 274877906944), ((15328293595 : Rat) / 68719476736)⟩, ⟨((884484231983 : Rat) / 2199023255552), ((884484231985 : Rat) / 2199023255552)⟩, ⟨((388894317173 : Rat) / 549755813888), ((194447158587 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G010082E0AtU_exact : edge q11EdgeS005G010082E0U q11EdgeS005G010082Y = q11EdgeS005G010082E0 := by
  refine q11Edge082_exact q11EdgeS005G010082E0U q11EdgeS005G010082Y q11EdgeS005G010082E0LogArgument q11EdgeS005G010082E0AtanArgument q11EdgeS005G010082E0LogValue q11EdgeS005G010082E0AtanValue q11EdgeS005G010082E0
    q11EdgeS005G010082E0LogArgument_exact q11EdgeS005G010082E0AtanArgument_exact q11EdgeS005G010082E0LogValue_exact q11EdgeS005G010082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082E0U = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (11394851455513409845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (11071493311381885841281 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082E0LogValue.lo = N3.frac (884484231983) (1099511627776) := by simp only [q11EdgeS005G010082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082E0LogValue.hi = N3.frac (884484231985) (1099511627776) := by simp only [q11EdgeS005G010082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (884484231983 : Int) * (2199023255552 : Int) = (884484231983 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.lo) = N3.frac (884484231983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (884484231985 : Int) * (2199023255552 : Int) = (884484231985 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.hi) = N3.frac (884484231985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082E0AtanValue.lo = N3.frac (388894317173) (549755813888) := by simp only [q11EdgeS005G010082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082E0AtanValue.hi = N3.frac (194447158587) (274877906944) := by simp only [q11EdgeS005G010082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((884484231983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1314539023569 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1314539023569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11071493311381885841281 : Int) * (-1314539023569 : Int) * (25057543344234544216944347709440000 : Int) = (-14553910006994658687871351852151889 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.lo) - (1 : Rat))) = N3.frac (-14553910006994658687871351852151889) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (388894317173 : Int) * (9788102868841618834743885824 : Int) = (7868416453720837122099921875 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082E0AtanValue.lo) = N3.frac (7868416453720837122099921875) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-14553910006994658687871351852151889 : Int) * 9788102868841618834743885824 + (7868416453720837122099921875 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (5589236114530684344704448147848111 : Int) * 25057543344234544216944347709440000 * 9788102868841618834743885824 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E0AtanValue.lo)) = N3.frac (5589236114530684344704448147848111) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((884484231985 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1314539023567 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1314539023567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11071493311381885841281 : Int) * (-1314539023567 : Int) * (25057543344234544216944347709440000 : Int) = (-14553910006972515701248588080469327 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.hi) - (1 : Rat))) = N3.frac (-14553910006972515701248588080469327) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (194447158587 : Int) * (4894051434420809417371942912 : Int) = (3934208226870534955281328125 : Int) * 2278970291102681969 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082E0AtanValue.hi) = N3.frac (3934208226870534955281328125) (4894051434420809417371942912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-14553910006972515701248588080469327 : Int) * 4894051434420809417371942912 + (3934208226870534955281328125 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (5589236114604623269791811919530673 : Int) * 25057543344234544216944347709440000 * 4894051434420809417371942912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E0AtanValue.hi)) = N3.frac (5589236114604623269791811919530673) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt79 : (245252697516 : Int) * 25057543344234544216944347709440000 ≤ (5589236114530684344704448147848111 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5589236114530684344704448147848111 : Int) * 1099511627776 < ((245252697516 : Int)+1) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E0AtanValue.lo))) = N3.frac (245252697516) 1099511627776 := root129_rdn_cert (245252697516 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt83 : ((245252697520 : Int)-1) * 25057543344234544216944347709440000 < (5589236114604623269791811919530673 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5589236114604623269791811919530673 : Int) * 1099511627776 ≤ (245252697520 : Int) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E0AtanValue.hi))) = N3.frac (245252697520) 1099511627776 := root129_rup_cert (245252697520 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082E0.g.lo = N3.frac (61313174379) (274877906944) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (245252697516 : Int) * 274877906944 = (61313174379 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E0AtanValue.lo))) = q11EdgeS005G010082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082E0.g.hi = N3.frac (15328293595) (68719476736) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (245252697520 : Int) * 68719476736 = (15328293595 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082E0AtanValue.hi))) = q11EdgeS005G010082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082E0.l.lo = N3.frac (884484231983) (2199023255552) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (884484231983 : Int) * 2199023255552 = (884484231983 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.lo) = q11EdgeS005G010082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082E0.l.hi = N3.frac (884484231985) (2199023255552) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (884484231985 : Int) * 2199023255552 = (884484231985 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082E0LogValue.hi) = q11EdgeS005G010082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082E0.a.lo = N3.frac (388894317173) (549755813888) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (388894317173 : Int) * 549755813888 = (388894317173 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082E0AtanValue.lo = q11EdgeS005G010082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082E0.a.hi = N3.frac (194447158587) (274877906944) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (194447158587 : Int) * 274877906944 = (194447158587 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082E0AtanValue.hi = q11EdgeS005G010082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082E0_exact : edge (q11EdgeS005G010082X) q11EdgeS005G010082Y = q11EdgeS005G010082E0 := by
  rw [q11EdgeS005G010082E0U_exact]
  exact q11EdgeS005G010082E0AtU_exact

end Li2Lean.P0.Q11Data
end
