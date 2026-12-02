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

def q11EdgeS005G010082F01U : Rat := ((28163770494652000608781 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082F01LogArgument : Rat := ((960874171064719957892560335009478794614305961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082F01AtanArgument : Rat := ((28163770494652000608781 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082F01U_exact : q11EdgeS005G010082X + frequencyEdge 1 = q11EdgeS005G010082F01U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 2 + (3 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (28163770494652000608781 : Int) * 11394851455513409845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X + frequencyEdge 1) = N3.frac (28163770494652000608781) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082F01U = N3.frac (28163770494652000608781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28163770494652000608781 : Int) * 11394851455513409845000 = (28163770494652000608781 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X + frequencyEdge 1) = q11EdgeS005G010082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082F01LogArgument_exact : q11EdgeS005G010082F01U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082F01LogArgument := by
  have hBridge1 : q11EdgeS005G010082F01U = N3.frac (28163770494652000608781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28163770494652000608781 : Int) * (28163770494652000608781 : Int) * (129842639693216074863882738618942924025000000 : Int) = (793197968475430595051737835009478794614305961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F01U * q11EdgeS005G010082F01U) = N3.frac (793197968475430595051737835009478794614305961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01U ^ 2) = (q11EdgeS005G010082F01U * q11EdgeS005G010082F01U) := pow_two q11EdgeS005G010082F01U
  have hBridge8 : (q11EdgeS005G010082F01U ^ 2) = N3.frac (793197968475430595051737835009478794614305961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((793197968475430595051737835009478794614305961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (960874171064719957892560335009478794614305961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082F01U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (960874171064719957892560335009478794614305961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082F01LogArgument = N3.frac (960874171064719957892560335009478794614305961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (960874171064719957892560335009478794614305961 : Int) * 129842639693216074863882738618942924025000000 = (960874171064719957892560335009478794614305961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082F01U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082F01AtanArgument_exact : q11EdgeS005G010082F01U / q11EdgeS005G010082Y = q11EdgeS005G010082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G010082F01U = N3.frac (28163770494652000608781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28163770494652000608781 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (28163770494652000608781 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F01U / q11EdgeS005G010082Y) = N3.frac (28163770494652000608781) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082F01AtanArgument = N3.frac (28163770494652000608781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28163770494652000608781 : Int) * 12948984616150000000000 = (28163770494652000608781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F01U / q11EdgeS005G010082Y) = q11EdgeS005G010082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082F01LogK : Int := 3
def q11EdgeS005G010082F01LogDown : Rat := ((508544576733 : Rat) / 549755813888)
def q11EdgeS005G010082F01LogUp : Rat := ((1017089153467 : Rat) / 1099511627776)
def q11EdgeS005G010082F01LogY : Rat := ((-41211237155 : Rat) / 1058300390621)
theorem q11EdgeS005G010082F01LogK_exact : logRed q11EdgeS005G010082F01LogArgument = q11EdgeS005G010082F01LogK := by
  have hBridge1 : q11EdgeS005G010082F01LogArgument = N3.frac (960874171064719957892560335009478794614305961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-11123255764678212746237655987616191766560359 : Int) * 960874171064719957892560335009478794614305961 + (82315402611030457415165104459034685959559800 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082F01LogArgument.num = (960874171064719957892560335009478794614305961 : Int) ∧ q11EdgeS005G010082F01LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-11123255764678212746237655987616191766560359) (82315402611030457415165104459034685959559800) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 960874171064719957892560335009478794614305961 := by decide +kernel
  have hInt6 : (960874171064719957892560335009478794614305961 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 960874171064719957892560335009478794614305961 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 129842639693216074863882738618942924025000000 := by decide +kernel
  have hInt9 : (129842639693216074863882738618942924025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 129842639693216074863882738618942924025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1038741117545728598911061908951543392200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (960874171064719957892560335009478794614305961 : Int) * 1 * (1038741117545728598911061908951543392200000000 : Int) = (960874171064719957892560335009478794614305961 : Int) * 129842639693216074863882738618942924025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F01LogArgument / pow2z (3 : Int)) = N3.frac (960874171064719957892560335009478794614305961) (1038741117545728598911061908951543392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1038741117545728598911061908951543392200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (960874171064719957892560335009478794614305961 : Int) * 3 ≤ (4 : Int) * 1038741117545728598911061908951543392200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1038741117545728598911061908951543392200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1038741117545728598911061908951543392200000000 ≤ (960874171064719957892560335009478794614305961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 146 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 960874171064719957892560335009478794614305961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G010082F01LogDown_exact : rdn (q11EdgeS005G010082F01LogArgument / pow2z q11EdgeS005G010082F01LogK) = q11EdgeS005G010082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogArgument = N3.frac (960874171064719957892560335009478794614305961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1038741117545728598911061908951543392200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (960874171064719957892560335009478794614305961 : Int) * 1 * (1038741117545728598911061908951543392200000000 : Int) = (960874171064719957892560335009478794614305961 : Int) * 129842639693216074863882738618942924025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F01LogArgument / pow2z q11EdgeS005G010082F01LogK) = N3.frac (960874171064719957892560335009478794614305961) (1038741117545728598911061908951543392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1038741117545728598911061908951543392200000000 : Nat) := by decide +kernel
  have hInt17 : (1017089153466 : Int) * 1038741117545728598911061908951543392200000000 ≤ (960874171064719957892560335009478794614305961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (960874171064719957892560335009478794614305961 : Int) * 1099511627776 < ((1017089153466 : Int)+1) * 1038741117545728598911061908951543392200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082F01LogArgument / pow2z q11EdgeS005G010082F01LogK)) = N3.frac (1017089153466) 1099511627776 := root129_rdn_cert (1017089153466 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F01LogDown = N3.frac (508544576733) (549755813888) := by simp only [q11EdgeS005G010082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1017089153466 : Int) * 549755813888 = (508544576733 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082F01LogArgument / pow2z q11EdgeS005G010082F01LogK)) = q11EdgeS005G010082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F01LogUp_exact : rup (q11EdgeS005G010082F01LogArgument / pow2z q11EdgeS005G010082F01LogK) = q11EdgeS005G010082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogArgument = N3.frac (960874171064719957892560335009478794614305961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1038741117545728598911061908951543392200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (960874171064719957892560335009478794614305961 : Int) * 1 * (1038741117545728598911061908951543392200000000 : Int) = (960874171064719957892560335009478794614305961 : Int) * 129842639693216074863882738618942924025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F01LogArgument / pow2z q11EdgeS005G010082F01LogK) = N3.frac (960874171064719957892560335009478794614305961) (1038741117545728598911061908951543392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1038741117545728598911061908951543392200000000 : Nat) := by decide +kernel
  have hInt17 : ((1017089153467 : Int)-1) * 1038741117545728598911061908951543392200000000 < (960874171064719957892560335009478794614305961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (960874171064719957892560335009478794614305961 : Int) * 1099511627776 ≤ (1017089153467 : Int) * 1038741117545728598911061908951543392200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082F01LogArgument / pow2z q11EdgeS005G010082F01LogK)) = N3.frac (1017089153467) 1099511627776 := root129_rup_cert (1017089153467 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F01LogUp = N3.frac (1017089153467) (1099511627776) := by simp only [q11EdgeS005G010082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1017089153467 : Int) * 1099511627776 = (1017089153467 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082F01LogArgument / pow2z q11EdgeS005G010082F01LogK)) = q11EdgeS005G010082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F01LogY_exact : logCoordinate q11EdgeS005G010082F01LogDown = q11EdgeS005G010082F01LogY := by
  have hBridge1 : q11EdgeS005G010082F01LogDown = N3.frac (508544576733) (549755813888) := by simp only [q11EdgeS005G010082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((508544576733 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-41211237155 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082F01LogDown - (1 : Rat)) = N3.frac (-41211237155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((508544576733 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1058300390621 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F01LogDown + (1 : Rat)) = N3.frac (1058300390621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-41211237155 : Int) * 549755813888 * (1058300390621 : Int) = (-41211237155 : Int) * 549755813888 * (1058300390621 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082F01LogDown - (1 : Rat)) / (q11EdgeS005G010082F01LogDown + (1 : Rat))) = N3.frac (-41211237155) (1058300390621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082F01LogDown = ((q11EdgeS005G010082F01LogDown - (1 : Rat)) / (q11EdgeS005G010082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082F01LogDown = N3.frac (-41211237155) (1058300390621) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-41211237155 : Int) * 1058300390621 = (-41211237155 : Int) * 1058300390621 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082F01LogDown = q11EdgeS005G010082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082F01LogH0 : Rat := ((111083557374458809410192098643703593519838294109292440389753235290107982405920867779716201792666398046605832925601951719188 : Rat) / 111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663)
def q11EdgeS005G010082F01LogH1 : Rat := ((33073970350740197417068678555455430286345365603136390719946627213681616750853103466136792104952021 : Rat) / 99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143)
def q11EdgeS005G010082F01LogH2 : Rat := ((88606379385699976715361787274063436199449382533862208014752368488177526048 : Rat) / 442551984278979629811783239783102147818029310197387871636788702745014962115)
def q11EdgeS005G010082F01LogH3 : Rat := ((11302925997079405285726104031236087786039530391229 : Rat) / 79027160033206807543429033019798914423277930875503)
def q11EdgeS005G010082F01LogH4 : Rat := ((1121389289025889445897116 : Rat) / 10079997451097050662890769)
def q11EdgeS005G010082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F01LogP1 : Rat := ((1698366067845652494025 : Rat) / 1119999716788561184765641)
def q11EdgeS005G010082F01LogP2 : Rat := ((2884447300409503490367088640000702660700625 : Rat) / 1254399365606457262594111635234903403544094140881)
def q11EdgeS005G010082F01LogP3 : Rat := ((4898847419504495985832499750199243326285395528465811885126265625 : Rat) / 1404926934218982951783438856454292532755648603801231338529487945222269721)
def q11EdgeS005G010082F01LogP4 : Rat := ((8320036228839672474427542781644225834095504532760949042884448250532060202815875390625 : Rat) / 1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161)
def q11EdgeS005G010082F01LogP5 : Rat := ((14130467214307805901258288570399138210562402102529084965321063587962336087012105356070562273820652353515625 : Rat) / 1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201)
def q11EdgeS005G010082F01LogP6 : Rat := ((23998706039585859277437320134884521598123467734417623721559790619169389342256883634726241728194490061755135282599849258056640625 : Rat) / 1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841)
theorem q11EdgeS005G010082F01LogH6_exact : hsum (q11EdgeS005G010082F01LogY ^ 2) 6 0 = q11EdgeS005G010082F01LogH6 := by
  have hBridge1 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge8 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082F01LogH5_exact : hsum (q11EdgeS005G010082F01LogY ^ 2) 5 1 = q11EdgeS005G010082F01LogH5 := by
  have hBridge1 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge8 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1698366067845652494025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1119999716788561184765641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH6)) = q11EdgeS005G010082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 5 0 q11EdgeS005G010082F01LogH6 q11EdgeS005G010082F01LogH5 q11EdgeS005G010082F01LogH6_exact hBridge32
theorem q11EdgeS005G010082F01LogH4_exact : hsum (q11EdgeS005G010082F01LogY ^ 2) 4 2 = q11EdgeS005G010082F01LogH4 := by
  have hBridge1 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge8 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogH4 = N3.frac (1121389289025889445897116) (10079997451097050662890769) := by simp only [q11EdgeS005G010082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1698366067845652494025 : Int) * (1 : Int) * (1119999716788561184765641 : Int) = (154396915258695681275 : Int) * 1119999716788561184765641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH5) = N3.frac (154396915258695681275) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10079997451097050662890769 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1119999716788561184765641 + (154396915258695681275 : Int) * 9) * (10079997451097050662890769 : Int) = (1121389289025889445897116 : Int) * 9 * 1119999716788561184765641 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH5)) = N3.frac (1121389289025889445897116) (10079997451097050662890769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10079997451097050662890769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10079997451097050662890769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1121389289025889445897116 : Int) * 10079997451097050662890769 = (1121389289025889445897116 : Int) * 10079997451097050662890769 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH5)) = q11EdgeS005G010082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 4 1 q11EdgeS005G010082F01LogH5 q11EdgeS005G010082F01LogH4 q11EdgeS005G010082F01LogH5_exact hBridge32
theorem q11EdgeS005G010082F01LogH3_exact : hsum (q11EdgeS005G010082F01LogY ^ 2) 3 3 = q11EdgeS005G010082F01LogH3 := by
  have hBridge1 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge8 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogH3 = N3.frac (11302925997079405285726104031236087786039530391229) (79027160033206807543429033019798914423277930875503) := by simp only [q11EdgeS005G010082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F01LogH4 = N3.frac (1121389289025889445897116) (10079997451097050662890769) := by simp only [q11EdgeS005G010082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10079997451097050662890769 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11289594290458115363347004717114130631896847267929 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1698366067845652494025 : Int) * (1121389289025889445897116 : Int) * (11289594290458115363347004717114130631896847267929 : Int) = (1904529517327131768442759160279593448954731900 : Int) * 1119999716788561184765641 * 10079997451097050662890769 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH4) = N3.frac (1904529517327131768442759160279593448954731900) (11289594290458115363347004717114130631896847267929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11289594290458115363347004717114130631896847267929 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (79027160033206807543429033019798914423277930875503 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11289594290458115363347004717114130631896847267929 + (1904529517327131768442759160279593448954731900 : Int) * 7) * (79027160033206807543429033019798914423277930875503 : Int) = (11302925997079405285726104031236087786039530391229 : Int) * 7 * 11289594290458115363347004717114130631896847267929 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH4)) = N3.frac (11302925997079405285726104031236087786039530391229) (79027160033206807543429033019798914423277930875503) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79027160033206807543429033019798914423277930875503 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (79027160033206807543429033019798914423277930875503 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11302925997079405285726104031236087786039530391229 : Int) * 79027160033206807543429033019798914423277930875503 = (11302925997079405285726104031236087786039530391229 : Int) * 79027160033206807543429033019798914423277930875503 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH4)) = q11EdgeS005G010082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 3 2 q11EdgeS005G010082F01LogH4 q11EdgeS005G010082F01LogH3 q11EdgeS005G010082F01LogH4_exact hBridge32
theorem q11EdgeS005G010082F01LogH2_exact : hsum (q11EdgeS005G010082F01LogY ^ 2) 2 4 = q11EdgeS005G010082F01LogH2 := by
  have hBridge1 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge8 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogH2 = N3.frac (88606379385699976715361787274063436199449382533862208014752368488177526048) (442551984278979629811783239783102147818029310197387871636788702745014962115) := by simp only [q11EdgeS005G010082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F01LogH3 = N3.frac (11302925997079405285726104031236087786039530391229) (79027160033206807543429033019798914423277930875503) := by simp only [q11EdgeS005G010082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (79027160033206807543429033019798914423277930875503 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88510396855795925962356647956620429563605862039477574327357740549002992423 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1698366067845652494025 : Int) * (11302925997079405285726104031236087786039530391229 : Int) * (88510396855795925962356647956620429563605862039477574327357740549002992423 : Int) = (19196505980810150601027863488601327168704098876926737478925587834906725 : Int) * 1119999716788561184765641 * 79027160033206807543429033019798914423277930875503 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH3) = N3.frac (19196505980810150601027863488601327168704098876926737478925587834906725) (88510396855795925962356647956620429563605862039477574327357740549002992423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88510396855795925962356647956620429563605862039477574327357740549002992423 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (442551984278979629811783239783102147818029310197387871636788702745014962115 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 88510396855795925962356647956620429563605862039477574327357740549002992423 + (19196505980810150601027863488601327168704098876926737478925587834906725 : Int) * 5) * (442551984278979629811783239783102147818029310197387871636788702745014962115 : Int) = (88606379385699976715361787274063436199449382533862208014752368488177526048 : Int) * 5 * 88510396855795925962356647956620429563605862039477574327357740549002992423 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH3)) = N3.frac (88606379385699976715361787274063436199449382533862208014752368488177526048) (442551984278979629811783239783102147818029310197387871636788702745014962115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (442551984278979629811783239783102147818029310197387871636788702745014962115 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (442551984278979629811783239783102147818029310197387871636788702745014962115 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88606379385699976715361787274063436199449382533862208014752368488177526048 : Int) * 442551984278979629811783239783102147818029310197387871636788702745014962115 = (88606379385699976715361787274063436199449382533862208014752368488177526048 : Int) * 442551984278979629811783239783102147818029310197387871636788702745014962115 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH3)) = q11EdgeS005G010082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 2 3 q11EdgeS005G010082F01LogH3 q11EdgeS005G010082F01LogH2 q11EdgeS005G010082F01LogH3_exact hBridge32
theorem q11EdgeS005G010082F01LogH1_exact : hsum (q11EdgeS005G010082F01LogY ^ 2) 1 5 = q11EdgeS005G010082F01LogH1 := by
  have hBridge1 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge8 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogH1 = N3.frac (33073970350740197417068678555455430286345365603136390719946627213681616750853103466136792104952021) (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143) := by simp only [q11EdgeS005G010082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F01LogH2 = N3.frac (88606379385699976715361787274063436199449382533862208014752368488177526048) (442551984278979629811783239783102147818029310197387871636788702745014962115) := by simp only [q11EdgeS005G010082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (442551984278979629811783239783102147818029310197387871636788702745014962115 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1698366067845652494025 : Int) * (88606379385699976715361787274063436199449382533862208014752368488177526048 : Int) * (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 : Int) = (30097213628666270242020621972894378437011505279547978043491541654313897063346991369089120372640 : Int) * 1119999716788561184765641 * 442551984278979629811783239783102147818029310197387871636788702745014962115 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH2) = N3.frac (30097213628666270242020621972894378437011505279547978043491541654313897063346991369089120372640) (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 + (30097213628666270242020621972894378437011505279547978043491541654313897063346991369089120372640 : Int) * 3) * (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 : Int) = (33073970350740197417068678555455430286345365603136390719946627213681616750853103466136792104952021 : Int) * 3 * 99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH2)) = N3.frac (33073970350740197417068678555455430286345365603136390719946627213681616750853103466136792104952021) (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33073970350740197417068678555455430286345365603136390719946627213681616750853103466136792104952021 : Int) * 99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 = (33073970350740197417068678555455430286345365603136390719946627213681616750853103466136792104952021 : Int) * 99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH2)) = q11EdgeS005G010082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 1 4 q11EdgeS005G010082F01LogH2 q11EdgeS005G010082F01LogH1 q11EdgeS005G010082F01LogH2_exact hBridge32
theorem q11EdgeS005G010082F01LogH0_exact : hsum (q11EdgeS005G010082F01LogY ^ 2) 0 6 = q11EdgeS005G010082F01LogH0 := by
  have hBridge1 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge8 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F01LogH0 = N3.frac (111083557374458809410192098643703593519838294109292440389753235290107982405920867779716201792666398046605832925601951719188) (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663) := by simp only [q11EdgeS005G010082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F01LogH1 = N3.frac (33073970350740197417068678555455430286345365603136390719946627213681616750853103466136792104952021) (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143) := by simp only [q11EdgeS005G010082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1698366067845652494025 : Int) * (33073970350740197417068678555455430286345365603136390719946627213681616750853103466136792104952021 : Int) * (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 : Int) = (56171708972630325140442842217681071654344981274453313096403788885375346649484500036179955283833965504837013111614174525 : Int) * 1119999716788561184765641 * 99131619411334593440479973800447607723725062293570528225709407016081908561369269424303108953738143 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH1) = N3.frac (56171708972630325140442842217681071654344981274453313096403788885375346649484500036179955283833965504837013111614174525) (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 + (56171708972630325140442842217681071654344981274453313096403788885375346649484500036179955283833965504837013111614174525 : Int) * 1) * (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 : Int) = (111083557374458809410192098643703593519838294109292440389753235290107982405920867779716201792666398046605832925601951719188 : Int) * 1 * 111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH1)) = N3.frac (111083557374458809410192098643703593519838294109292440389753235290107982405920867779716201792666398046605832925601951719188) (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (111083557374458809410192098643703593519838294109292440389753235290107982405920867779716201792666398046605832925601951719188 : Int) * 111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 = (111083557374458809410192098643703593519838294109292440389753235290107982405920867779716201792666398046605832925601951719188 : Int) * 111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F01LogY ^ 2) * q11EdgeS005G010082F01LogH1)) = q11EdgeS005G010082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 0 5 q11EdgeS005G010082F01LogH1 q11EdgeS005G010082F01LogH0 q11EdgeS005G010082F01LogH1_exact hBridge32
theorem q11EdgeS005G010082F01LogP0_exact : (q11EdgeS005G010082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F01LogP0 := by
  have hBridge1 : q11EdgeS005G010082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082F01LogP1_exact : (q11EdgeS005G010082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F01LogP1 := by
  have hBridge1 : q11EdgeS005G010082F01LogP1 = N3.frac (1698366067845652494025) (1119999716788561184765641) := by simp only [q11EdgeS005G010082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge10 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1698366067845652494025 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1 * 1119999716788561184765641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F01LogP0 * (q11EdgeS005G010082F01LogY ^ 2)) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1698366067845652494025 : Int) * 1119999716788561184765641 = (1698366067845652494025 : Int) * 1119999716788561184765641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F01LogP0 * (q11EdgeS005G010082F01LogY ^ 2)) = q11EdgeS005G010082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 0 q11EdgeS005G010082F01LogP0 q11EdgeS005G010082F01LogP1 q11EdgeS005G010082F01LogP0_exact hBridge19
theorem q11EdgeS005G010082F01LogP2_exact : (q11EdgeS005G010082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F01LogP2 := by
  have hBridge1 : q11EdgeS005G010082F01LogP2 = N3.frac (2884447300409503490367088640000702660700625) (1254399365606457262594111635234903403544094140881) := by simp only [q11EdgeS005G010082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F01LogP1 = N3.frac (1698366067845652494025) (1119999716788561184765641) := by simp only [q11EdgeS005G010082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge10 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge9.trans hBridge8
  have hInt11 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1254399365606457262594111635234903403544094140881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1698366067845652494025 : Int) * (1698366067845652494025 : Int) * (1254399365606457262594111635234903403544094140881 : Int) = (2884447300409503490367088640000702660700625 : Int) * 1119999716788561184765641 * 1119999716788561184765641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F01LogP1 * (q11EdgeS005G010082F01LogY ^ 2)) = N3.frac (2884447300409503490367088640000702660700625) (1254399365606457262594111635234903403544094140881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1254399365606457262594111635234903403544094140881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1254399365606457262594111635234903403544094140881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2884447300409503490367088640000702660700625 : Int) * 1254399365606457262594111635234903403544094140881 = (2884447300409503490367088640000702660700625 : Int) * 1254399365606457262594111635234903403544094140881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F01LogP1 * (q11EdgeS005G010082F01LogY ^ 2)) = q11EdgeS005G010082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 1 q11EdgeS005G010082F01LogP1 q11EdgeS005G010082F01LogP2 q11EdgeS005G010082F01LogP1_exact hBridge19
theorem q11EdgeS005G010082F01LogP3_exact : (q11EdgeS005G010082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F01LogP3 := by
  have hBridge1 : q11EdgeS005G010082F01LogP3 = N3.frac (4898847419504495985832499750199243326285395528465811885126265625) (1404926934218982951783438856454292532755648603801231338529487945222269721) := by simp only [q11EdgeS005G010082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F01LogP2 = N3.frac (2884447300409503490367088640000702660700625) (1254399365606457262594111635234903403544094140881) := by simp only [q11EdgeS005G010082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge10 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge9.trans hBridge8
  have hInt11 : (1254399365606457262594111635234903403544094140881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1404926934218982951783438856454292532755648603801231338529487945222269721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2884447300409503490367088640000702660700625 : Int) * (1698366067845652494025 : Int) * (1404926934218982951783438856454292532755648603801231338529487945222269721 : Int) = (4898847419504495985832499750199243326285395528465811885126265625 : Int) * 1254399365606457262594111635234903403544094140881 * 1119999716788561184765641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F01LogP2 * (q11EdgeS005G010082F01LogY ^ 2)) = N3.frac (4898847419504495985832499750199243326285395528465811885126265625) (1404926934218982951783438856454292532755648603801231338529487945222269721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1404926934218982951783438856454292532755648603801231338529487945222269721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1404926934218982951783438856454292532755648603801231338529487945222269721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4898847419504495985832499750199243326285395528465811885126265625 : Int) * 1404926934218982951783438856454292532755648603801231338529487945222269721 = (4898847419504495985832499750199243326285395528465811885126265625 : Int) * 1404926934218982951783438856454292532755648603801231338529487945222269721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F01LogP2 * (q11EdgeS005G010082F01LogY ^ 2)) = q11EdgeS005G010082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 2 q11EdgeS005G010082F01LogP2 q11EdgeS005G010082F01LogP3 q11EdgeS005G010082F01LogP2_exact hBridge19
theorem q11EdgeS005G010082F01LogP4_exact : (q11EdgeS005G010082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F01LogP4 := by
  have hBridge1 : q11EdgeS005G010082F01LogP4 = N3.frac (8320036228839672474427542781644225834095504532760949042884448250532060202815875390625) (1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161) := by simp only [q11EdgeS005G010082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F01LogP3 = N3.frac (4898847419504495985832499750199243326285395528465811885126265625) (1404926934218982951783438856454292532755648603801231338529487945222269721) := by simp only [q11EdgeS005G010082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge10 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge9.trans hBridge8
  have hInt11 : (1404926934218982951783438856454292532755648603801231338529487945222269721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4898847419504495985832499750199243326285395528465811885126265625 : Int) * (1698366067845652494025 : Int) * (1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161 : Int) = (8320036228839672474427542781644225834095504532760949042884448250532060202815875390625 : Int) * 1404926934218982951783438856454292532755648603801231338529487945222269721 * 1119999716788561184765641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F01LogP3 * (q11EdgeS005G010082F01LogY ^ 2)) = N3.frac (8320036228839672474427542781644225834095504532760949042884448250532060202815875390625) (1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8320036228839672474427542781644225834095504532760949042884448250532060202815875390625 : Int) * 1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161 = (8320036228839672474427542781644225834095504532760949042884448250532060202815875390625 : Int) * 1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F01LogP3 * (q11EdgeS005G010082F01LogY ^ 2)) = q11EdgeS005G010082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 3 q11EdgeS005G010082F01LogP3 q11EdgeS005G010082F01LogP4 q11EdgeS005G010082F01LogP3_exact hBridge19
theorem q11EdgeS005G010082F01LogP5_exact : (q11EdgeS005G010082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F01LogP5 := by
  have hBridge1 : q11EdgeS005G010082F01LogP5 = N3.frac (14130467214307805901258288570399138210562402102529084965321063587962336087012105356070562273820652353515625) (1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201) := by simp only [q11EdgeS005G010082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F01LogP4 = N3.frac (8320036228839672474427542781644225834095504532760949042884448250532060202815875390625) (1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161) := by simp only [q11EdgeS005G010082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge10 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge9.trans hBridge8
  have hInt11 : (1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8320036228839672474427542781644225834095504532760949042884448250532060202815875390625 : Int) * (1698366067845652494025 : Int) * (1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201 : Int) = (14130467214307805901258288570399138210562402102529084965321063587962336087012105356070562273820652353515625 : Int) * 1573517768433882435563174187308692186090874004659849654376339793906062040656655070227033475456161 * 1119999716788561184765641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F01LogP4 * (q11EdgeS005G010082F01LogY ^ 2)) = N3.frac (14130467214307805901258288570399138210562402102529084965321063587962336087012105356070562273820652353515625) (1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14130467214307805901258288570399138210562402102529084965321063587962336087012105356070562273820652353515625 : Int) * 1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201 = (14130467214307805901258288570399138210562402102529084965321063587962336087012105356070562273820652353515625 : Int) * 1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F01LogP4 * (q11EdgeS005G010082F01LogY ^ 2)) = q11EdgeS005G010082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 4 q11EdgeS005G010082F01LogP4 q11EdgeS005G010082F01LogP5 q11EdgeS005G010082F01LogP4_exact hBridge19
theorem q11EdgeS005G010082F01LogP6_exact : (q11EdgeS005G010082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F01LogP6 := by
  have hBridge1 : q11EdgeS005G010082F01LogP6 = N3.frac (23998706039585859277437320134884521598123467734417623721559790619169389342256883634726241728194490061755135282599849258056640625) (1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841) := by simp only [q11EdgeS005G010082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F01LogP5 = N3.frac (14130467214307805901258288570399138210562402102529084965321063587962336087012105356070562273820652353515625) (1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201) := by simp only [q11EdgeS005G010082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge10 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge9.trans hBridge8
  have hInt11 : (1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14130467214307805901258288570399138210562402102529084965321063587962336087012105356070562273820652353515625 : Int) * (1698366067845652494025 : Int) * (1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841 : Int) = (23998706039585859277437320134884521598123467734417623721559790619169389342256883634726241728194490061755135282599849258056640625 : Int) * 1762339455007717128334153266690252578542602367111396620264394150813057254909069575867936854561628001287317395436354564201 * 1119999716788561184765641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F01LogP5 * (q11EdgeS005G010082F01LogY ^ 2)) = N3.frac (23998706039585859277437320134884521598123467734417623721559790619169389342256883634726241728194490061755135282599849258056640625) (1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23998706039585859277437320134884521598123467734417623721559790619169389342256883634726241728194490061755135282599849258056640625 : Int) * 1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841 = (23998706039585859277437320134884521598123467734417623721559790619169389342256883634726241728194490061755135282599849258056640625 : Int) * 1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F01LogP5 * (q11EdgeS005G010082F01LogY ^ 2)) = q11EdgeS005G010082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01LogY ^ 2) 5 q11EdgeS005G010082F01LogP5 q11EdgeS005G010082F01LogP6 q11EdgeS005G010082F01LogP5_exact hBridge19
def q11EdgeS005G010082F01LogPositive : QI := ⟨((275086843239 : Rat) / 137438953472), ((1100347372957 : Rat) / 549755813888)⟩
theorem q11EdgeS005G010082F01LogPositive_exact : logPos q11EdgeS005G010082F01LogArgument q11EdgeS005G010082F01LogK = q11EdgeS005G010082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082F01LogArgument q11EdgeS005G010082F01LogK q11EdgeS005G010082F01LogDown q11EdgeS005G010082F01LogUp q11EdgeS005G010082F01LogY q11EdgeS005G010082F01LogH0 q11EdgeS005G010082F01LogP6 q11EdgeS005G010082F01LogPositive
    q11EdgeS005G010082F01LogDown_exact q11EdgeS005G010082F01LogUp_exact q11EdgeS005G010082F01LogY_exact q11EdgeS005G010082F01LogH0_exact q11EdgeS005G010082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F01LogDown = N3.frac (508544576733) (549755813888) := by simp only [q11EdgeS005G010082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F01LogUp = N3.frac (1017089153467) (1099511627776) := by simp only [q11EdgeS005G010082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F01LogY = N3.frac (-41211237155) (1058300390621) := by simp only [q11EdgeS005G010082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082F01LogH0 = N3.frac (111083557374458809410192098643703593519838294109292440389753235290107982405920867779716201792666398046605832925601951719188) (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663) := by simp only [q11EdgeS005G010082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F01LogP6 = N3.frac (23998706039585859277437320134884521598123467734417623721559790619169389342256883634726241728194490061755135282599849258056640625) (1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841) := by simp only [q11EdgeS005G010082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (508544576733 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1058300390621 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-41211237155 : Int) * 1 < (0 : Int) * 1058300390621 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082F01LogY) = N3.frac (41211237155) (1058300390621) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-41211237155) (1058300390621))
  have hInt18 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-41211237155 : Int) * (111083557374458809410192098643703593519838294109292440389753235290107982405920867779716201792666398046605832925601951719188 : Int) * (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 : Int) = (-4577890826979871134382372251312822640071777135788690250150821211469155288488972358233282690673411069698301723503289503430316632030140 : Int) * 1058300390621 * 111027385665486179085051655801485912448183949128017987076656831501222607059271383279680021837382564081100995912490337544663 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0) = N3.frac (-4577890826979871134382372251312822640071777135788690250150821211469155288488972358233282690673411069698301723503289503430316632030140) (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4577890826979871134382372251312822640071777135788690250150821211469155288488972358233282690673411069698301723503289503430316632030140 : Int) * (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 : Int) = (-9155781653959742268764744502625645280143554271577380500301642422938310576977944716466565381346822139396603447006579006860633264060280 : Int) * 1 * 117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) = N3.frac (-9155781653959742268764744502625645280143554271577380500301642422938310576977944716466565381346822139396603447006579006860633264060280) (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2088894149465169081823445288260949682086193885917422660230935904357757112060992924872051106750281021738705094150674629564742915532343464270872813983650469261 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41211237155 : Int) * (23998706039585859277437320134884521598123467734417623721559790619169389342256883634726241728194490061755135282599849258056640625 : Int) * (2088894149465169081823445288260949682086193885917422660230935904357757112060992924872051106750281021738705094150674629564742915532343464270872813983650469261 : Int) = (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875 : Int) * 1058300390621 * 1973819690493950450142706702321378545409605120922291146597983491549511158933567524409875417405589718746899336216676762043134696665430518873417841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) = N3.frac (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875) (2088894149465169081823445288260949682086193885917422660230935904357757112060992924872051106750281021738705094150674629564742915532343464270872813983650469261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1058300390621 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-41211237155 : Int) * (-41211237155 : Int) * (1119999716788561184765641 : Int) = (1698366067845652494025 : Int) * 1058300390621 * 1058300390621 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) = N3.frac (1698366067845652494025) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082F01LogY ^ 2) = (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogY) := pow_two q11EdgeS005G010082F01LogY
  have hBridge39 : (q11EdgeS005G010082F01LogY ^ 2) = N3.frac (1698366067845652494025) (1119999716788561184765641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1119999716788561184765641 - (1698366067845652494025 : Int) * 1) * (1119999716788561184765641 : Int) = (1118301350720715532271616 : Int) * 1 * 1119999716788561184765641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2)) = N3.frac (1118301350720715532271616) (1119999716788561184765641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2088894149465169081823445288260949682086193885917422660230935904357757112060992924872051106750281021738705094150674629564742915532343464270872813983650469261 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1119999716788561184765641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2085726553179568680444054544677747941959272673728861019859738359775450043790118955697930391092415577180021768555578612923367476809835012668216595881431924736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1118301350720715532271616 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875 : Int) * 1119999716788561184765641 * (2085726553179568680444054544677747941959272673728861019859738359775450043790118955697930391092415577180021768555578612923367476809835012668216595881431924736 : Int) = (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875 : Int) * 2088894149465169081823445288260949682086193885917422660230935904357757112060992924872051106750281021738705094150674629564742915532343464270872813983650469261 * (1118301350720715532271616 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))) = N3.frac (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875) (2085726553179568680444054544677747941959272673728861019859738359775450043790118955697930391092415577180021768555578612923367476809835012668216595881431924736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2085726553179568680444054544677747941959272673728861019859738359775450043790118955697930391092415577180021768555578612923367476809835012668216595881431924736 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875 : Int) * (1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368 : Int) = (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875 : Int) * 1 * 2085726553179568680444054544677747941959272673728861019859738359775450043790118955697930391092415577180021768555578612923367476809835012668216595881431924736 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2)))) = N3.frac (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875) (1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G010082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G010082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G010082F01LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1017089153467 : Int) * 549755813888 - (508544576733 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082F01LogUp - q11EdgeS005G010082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1017089153466 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (508544576733 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1017089153466 : Int) = (1 : Int) * 1099511627776 * (508544576733 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F01LogUp - q11EdgeS005G010082F01LogDown) / q11EdgeS005G010082F01LogDown) = N3.frac (1) (1017089153466) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-9155781653959742268764744502625645280143554271577380500301642422938310576977944716466565381346822139396603447006579006860633264060280 : Int) * 1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368 - (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875 : Int) * 117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723) * (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) = (-1706487165087854466254005178758733097094184340829096314594242139298791828056738391371184832654943662079947408199852180680016602301145241173076393095790361455 : Int) * 117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 * 1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) = N3.frac (-1706487165087854466254005178758733097094184340829096314594242139298791828056738391371184832654943662079947408199852180680016602301145241173076393095790361455) (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1706487165087854466254005178758733097094184340829096314594242139298791828056738391371184832654943662079947408199852180680016602301145241173076393095790361455 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728) * (10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 : Int) = (20901465629200085530318914532451053898037166787077481045191206261088325239158023687489453312104664500780611997459621607029416575394465416470806787922779149485447397123157189 : Int) * 21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) + ((q11EdgeS005G010082F01LogK : Rat) * L2.lo)) = N3.frac (20901465629200085530318914532451053898037166787077481045191206261088325239158023687489453312104664500780611997459621607029416575394465416470806787922779149485447397123157189) (10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-9155781653959742268764744502625645280143554271577380500301642422938310576977944716466565381346822139396603447006579006860633264060280 : Int) * 1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368 + (989016366010503664666926340726382608118985831774075247000754217718733993300277894401941541362480179899281475670330332741023011219482421875 : Int) * 117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723) * (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) = (-1706487165087854424715317806317579181083278030321026773596837204787631454025061247184357114043272097198402670975684624910194624147271266050109921877528642705 : Int) * 117500325619412439363586927716675381976141679784243828058740054648512062889902897024532375202391777707243747897940648556404994933805723 * 1042863276589784340222027272338873970979636336864430509929869179887725021895059477848965195546207788590010884277789306461683738404917506334108297940715962368 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) = N3.frac (-1706487165087854424715317806317579181083278030321026773596837204787631454025061247184357114043272097198402670975684624910194624147271266050109921877528642705) (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1017089153466 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1706487165087854424715317806317579181083278030321026773596837204787631454025061247184357114043272097198402670975684624910194624147271266050109921877528642705 : Int) * 1017089153466 + (1 : Int) * 21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728) * (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) = (-1706487165066322262334316105206019121017305263625097755274241724143273664086688464883615644546268480721070444149789637837250674011856265961715627899816215697 : Int) * 21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 * 1017089153466 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) + ((q11EdgeS005G010082F01LogUp - q11EdgeS005G010082F01LogDown) / q11EdgeS005G010082F01LogDown)) = N3.frac (-1706487165066322262334316105206019121017305263625097755274241724143273664086688464883615644546268480721070444149789637837250674011856265961715627899816215697) (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1706487165066322262334316105206019121017305263625097755274241724143273664086688464883615644546268480721070444149789637837250674011856265961715627899816215697 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728) * (10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 : Int) = (20901465629210352885277157645004588591521886442763548444927475975624027604125194252532185486257069251825534717114407542204328367195340937901035422144563716678025151511139131 : Int) * 21900128808385471144662572719116353390572363074153040708527252777642225459796249034828269106470363560390228569833575435695358506503267633016274256755035209728 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) + ((q11EdgeS005G010082F01LogUp - q11EdgeS005G010082F01LogDown) / q11EdgeS005G010082F01LogDown)) + ((q11EdgeS005G010082F01LogK : Rat) * L2.hi)) = N3.frac (20901465629210352885277157645004588591521886442763548444927475975624027604125194252532185486257069251825534717114407542204328367195340937901035422144563716678025151511139131) (10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2200694745912 : Int) * 10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 ≤ (20901465629200085530318914532451053898037166787077481045191206261088325239158023687489453312104664500780611997459621607029416575394465416470806787922779149485447397123157189 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (20901465629200085530318914532451053898037166787077481045191206261088325239158023687489453312104664500780611997459621607029416575394465416470806787922779149485447397123157189 : Int) * 1099511627776 < ((2200694745912 : Int)+1) * 10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) + ((q11EdgeS005G010082F01LogK : Rat) * L2.lo))) = N3.frac (2200694745912) 1099511627776 := root129_rdn_cert (2200694745912 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2200694745914 : Int)-1) * 10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 < (20901465629210352885277157645004588591521886442763548444927475975624027604125194252532185486257069251825534717114407542204328367195340937901035422144563716678025151511139131 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (20901465629210352885277157645004588591521886442763548444927475975624027604125194252532185486257069251825534717114407542204328367195340937901035422144563716678025151511139131 : Int) * 1099511627776 ≤ (2200694745914 : Int) * 10442795185272918293315206870611359305654698884083290437949777973958122949503063695348867943988019733615030560414111821983031514407762352474343422296064000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) + ((q11EdgeS005G010082F01LogUp - q11EdgeS005G010082F01LogDown) / q11EdgeS005G010082F01LogDown)) + ((q11EdgeS005G010082F01LogK : Rat) * L2.hi))) = N3.frac (2200694745914) 1099511627776 := root129_rup_cert (2200694745914 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082F01LogPositive.lo = N3.frac (275086843239) (137438953472) := by simp only [q11EdgeS005G010082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082F01LogPositive.hi = N3.frac (1100347372957) (549755813888) := by simp only [q11EdgeS005G010082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2200694745912 : Int) * 137438953472 = (275086843239 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) + ((q11EdgeS005G010082F01LogK : Rat) * L2.lo))) = q11EdgeS005G010082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2200694745914 : Int) * 549755813888 = (1100347372957 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082F01LogY * q11EdgeS005G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F01LogY) * q11EdgeS005G010082F01LogP6) / ((1 : Rat) - (q11EdgeS005G010082F01LogY ^ 2))))) + ((q11EdgeS005G010082F01LogUp - q11EdgeS005G010082F01LogDown) / q11EdgeS005G010082F01LogDown)) + ((q11EdgeS005G010082F01LogK : Rat) * L2.hi))) = q11EdgeS005G010082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082F01LogValue : QI := ⟨((275086843239 : Rat) / 137438953472), ((1100347372957 : Rat) / 549755813888)⟩
theorem q11EdgeS005G010082F01LogValue_exact : logI q11EdgeS005G010082F01LogArgument = q11EdgeS005G010082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082F01LogArgument q11EdgeS005G010082F01LogK q11EdgeS005G010082F01LogPositive q11EdgeS005G010082F01LogValue q11EdgeS005G010082F01LogK_exact q11EdgeS005G010082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F01LogArgument = N3.frac (960874171064719957892560335009478794614305961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (960874171064719957892560335009478794614305961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F01LogPositive.lo = N3.frac (275086843239) (137438953472) := by simp only [q11EdgeS005G010082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082F01LogPositive.hi = N3.frac (1100347372957) (549755813888) := by simp only [q11EdgeS005G010082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082F01LogValue.lo = N3.frac (275086843239) (137438953472) := by simp only [q11EdgeS005G010082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082F01LogValue.hi = N3.frac (1100347372957) (549755813888) := by simp only [q11EdgeS005G010082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (275086843239 : Int) * 137438953472 = (275086843239 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F01LogPositive.lo = q11EdgeS005G010082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1100347372957 : Int) * 549755813888 = (1100347372957 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082F01LogPositive.hi = q11EdgeS005G010082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082F01AtanMagnitude : Rat := ((28163770494652000608781 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082F01AtanReduced : Rat := ((12948984616150000000000 : Rat) / 28163770494652000608781)
def q11EdgeS005G010082F01AtanRatio : Rat := ((-2265801262352000608781 : Rat) / 69276525605454001217562)
def q11EdgeS005G010082F01AtanDown : Rat := ((-35961313193 : Rat) / 1099511627776)
def q11EdgeS005G010082F01AtanUp : Rat := ((-4495164149 : Rat) / 137438953472)
def q11EdgeS005G010082F01AtanIndex : Nat := 2
theorem q11EdgeS005G010082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082F01AtanArgument = q11EdgeS005G010082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082F01AtanArgument = N3.frac (28163770494652000608781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12948984616150000000000 ≤ (28163770494652000608781 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082F01AtanMagnitude = N3.frac (28163770494652000608781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28163770494652000608781 : Int) * 12948984616150000000000 = (28163770494652000608781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082F01AtanArgument = q11EdgeS005G010082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082F01AtanMagnitude = q11EdgeS005G010082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G010082F01AtanMagnitude = N3.frac (28163770494652000608781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12948984616150000000000 < (28163770494652000608781 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12948984616150000000000 * (28163770494652000608781 : Int) = (12948984616150000000000 : Int) * 1 * (28163770494652000608781 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G010082F01AtanMagnitude) = N3.frac (12948984616150000000000) (28163770494652000608781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G010082F01AtanReduced = N3.frac (12948984616150000000000) (28163770494652000608781) := by simp only [q11EdgeS005G010082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12948984616150000000000 : Int) * 28163770494652000608781 = (12948984616150000000000 : Int) * 28163770494652000608781 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G010082F01AtanMagnitude) = q11EdgeS005G010082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G010082F01AtanIndex_exact : atIdx q11EdgeS005G010082F01AtanReduced = q11EdgeS005G010082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G010082F01AtanReduced = N3.frac (12948984616150000000000) (28163770494652000608781) := by simp only [q11EdgeS005G010082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (28163770494652000608781 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 28163770494652000608781 ≤ (12948984616150000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (28163770494652000608781 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 28163770494652000608781 ≤ (12948984616150000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (28163770494652000608781 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (12948984616150000000000 : Int) * 8 < (5 : Int) * 28163770494652000608781 := by decide +kernel
  have hBridge37 : q11EdgeS005G010082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G010082F01AtanIndex]
theorem q11EdgeS005G010082F01AtanRatio_exact : (q11EdgeS005G010082F01AtanReduced - (q11EdgeS005G010082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082F01AtanReduced * ((q11EdgeS005G010082F01AtanIndex : Rat) / 4)) = q11EdgeS005G010082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G010082F01AtanReduced = N3.frac (12948984616150000000000) (28163770494652000608781) := by simp only [q11EdgeS005G010082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G010082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G010082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G010082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (56327540989304001217562 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12948984616150000000000 : Int) * 2 - (1 : Int) * 28163770494652000608781) * (56327540989304001217562 : Int) = (-2265801262352000608781 : Int) * 28163770494652000608781 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082F01AtanReduced - ((q11EdgeS005G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2265801262352000608781) (56327540989304001217562) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12948984616150000000000 : Int) * (1 : Int) * (28163770494652000608781 : Int) = (6474492308075000000000 : Int) * 28163770494652000608781 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F01AtanReduced * ((q11EdgeS005G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6474492308075000000000) (28163770494652000608781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 28163770494652000608781 + (6474492308075000000000 : Int) * 1) * (28163770494652000608781 : Int) = (34638262802727000608781 : Int) * 1 * 28163770494652000608781 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082F01AtanReduced * ((q11EdgeS005G010082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34638262802727000608781) (28163770494652000608781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56327540989304001217562 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (28163770494652000608781 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (69276525605454001217562 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34638262802727000608781 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2265801262352000608781 : Int) * 28163770494652000608781 * (69276525605454001217562 : Int) = (-2265801262352000608781 : Int) * 56327540989304001217562 * (34638262802727000608781 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082F01AtanReduced - ((q11EdgeS005G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F01AtanReduced * ((q11EdgeS005G010082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2265801262352000608781) (69276525605454001217562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082F01AtanRatio = N3.frac (-2265801262352000608781) (69276525605454001217562) := by simp only [q11EdgeS005G010082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (69276525605454001217562 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (69276525605454001217562 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2265801262352000608781 : Int) * 69276525605454001217562 = (-2265801262352000608781 : Int) * 69276525605454001217562 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082F01AtanReduced - ((q11EdgeS005G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F01AtanReduced * ((q11EdgeS005G010082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082F01AtanDown_exact : rdn q11EdgeS005G010082F01AtanRatio = q11EdgeS005G010082F01AtanDown := by
  have hBridge1 : q11EdgeS005G010082F01AtanRatio = N3.frac (-2265801262352000608781) (69276525605454001217562) := by simp only [q11EdgeS005G010082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (69276525605454001217562 : Nat) := by decide +kernel
  have hInt3 : (-35961313193 : Int) * 69276525605454001217562 ≤ (-2265801262352000608781 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2265801262352000608781 : Int) * 1099511627776 < ((-35961313193 : Int)+1) * 69276525605454001217562 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082F01AtanRatio) = N3.frac (-35961313193) 1099511627776 := root129_rdn_cert (-35961313193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-35961313193 : Int) * 1099511627776 = (-35961313193 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082F01AtanRatio) = q11EdgeS005G010082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082F01AtanUp_exact : rup q11EdgeS005G010082F01AtanRatio = q11EdgeS005G010082F01AtanUp := by
  have hBridge1 : q11EdgeS005G010082F01AtanRatio = N3.frac (-2265801262352000608781) (69276525605454001217562) := by simp only [q11EdgeS005G010082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (69276525605454001217562 : Nat) := by decide +kernel
  have hInt3 : ((-35961313192 : Int)-1) * 69276525605454001217562 < (-2265801262352000608781 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2265801262352000608781 : Int) * 1099511627776 ≤ (-35961313192 : Int) * 69276525605454001217562 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082F01AtanRatio) = N3.frac (-35961313192) 1099511627776 := root129_rup_cert (-35961313192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F01AtanUp = N3.frac (-4495164149) (137438953472) := by simp only [q11EdgeS005G010082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-35961313192 : Int) * 137438953472 = (-4495164149 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082F01AtanRatio) = q11EdgeS005G010082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082F01AtanH0 : Rat := ((8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G010082F01AtanH1 : Rat := ((2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G010082F01AtanH2 : Rat := ((1223490225111758998297882594879249355698996135498295941124911567710075772213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G010082F01AtanH3 : Rat := ((144568385482731706945826282582091133905004756958239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G010082F01AtanH4 : Rat := ((13286545071341835599070695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G010082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F01AtanP1 : Rat := ((1293216046565035855249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G010082F01AtanP2 : Rat := ((1672407743093300985465945768624968880852001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G010082F01AtanP3 : Rat := ((2162784529767872848955947049676938299108131806736266764828003249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G010082F01AtanP4 : Rat := ((2796947659158428630054261406421885462497550662542677699761928302596938622183665704001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G010082F01AtanP5 : Rat := ((3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G010082F01AtanP6 : Rat := ((4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G010082F01AtanH6_exact : hsum (-q11EdgeS005G010082F01AtanDown ^ 2) 6 0 = q11EdgeS005G010082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge8 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (-1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082F01AtanH5_exact : hsum (-q11EdgeS005G010082F01AtanDown ^ 2) 5 1 = q11EdgeS005G010082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge8 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (-1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1293216046565035855249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH6)) = q11EdgeS005G010082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F01AtanDown ^ 2) 5 0 q11EdgeS005G010082F01AtanH6 q11EdgeS005G010082F01AtanH5 q11EdgeS005G010082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_11c39886f3269c90 : q11EdgeS005G010082F01AtanH4 = N3.frac (13286545071341835599070695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanH4_exact : hsum (-q11EdgeS005G010082F01AtanDown ^ 2) 4 2 = q11EdgeS005G010082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge8 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (-1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F01AtanH4 = N3.frac (13286545071341835599070695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11c39886f3269c90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1293216046565035855249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1293216046565035855249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH5) = N3.frac (-1293216046565035855249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1293216046565035855249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286545071341835599070695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH5)) = N3.frac (13286545071341835599070695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286545071341835599070695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286545071341835599070695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH5)) = q11EdgeS005G010082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F01AtanDown ^ 2) 4 1 q11EdgeS005G010082F01AtanH5 q11EdgeS005G010082F01AtanH4 q11EdgeS005G010082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81d7756386321be2 : q11EdgeS005G010082F01AtanH3 = N3.frac (144568385482731706945826282582091133905004756958239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanH3_exact : hsum (-q11EdgeS005G010082F01AtanDown ^ 2) 3 3 = q11EdgeS005G010082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge8 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (-1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F01AtanH3 = N3.frac (144568385482731706945826282582091133905004756958239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81d7756386321be2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F01AtanH4 = N3.frac (13286545071341835599070695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11c39886f3269c90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1293216046565035855249 : Int) * (13286545071341835599070695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17182373289668850905502265260126434418937828055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH4) = N3.frac (-17182373289668850905502265260126434418937828055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17182373289668850905502265260126434418937828055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144568385482731706945826282582091133905004756958239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH4)) = N3.frac (144568385482731706945826282582091133905004756958239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144568385482731706945826282582091133905004756958239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144568385482731706945826282582091133905004756958239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH4)) = q11EdgeS005G010082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F01AtanDown ^ 2) 3 2 q11EdgeS005G010082F01AtanH4 q11EdgeS005G010082F01AtanH3 q11EdgeS005G010082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ea79237591c41b0 : q11EdgeS005G010082F01AtanH2 = N3.frac (1223490225111758998297882594879249355698996135498295941124911567710075772213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanH2_exact : hsum (-q11EdgeS005G010082F01AtanDown ^ 2) 2 4 = q11EdgeS005G010082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge8 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (-1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F01AtanH2 = N3.frac (1223490225111758998297882594879249355698996135498295941124911567710075772213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ea79237591c41b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F01AtanH3 = N3.frac (144568385482731706945826282582091133905004756958239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81d7756386321be2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1293216046565035855249 : Int) * (144568385482731706945826282582091133905004756958239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-186958155932268420668514627118635153890041007301599370672305957141946511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH3) = N3.frac (-186958155932268420668514627118635153890041007301599370672305957141946511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-186958155932268420668514627118635153890041007301599370672305957141946511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223490225111758998297882594879249355698996135498295941124911567710075772213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH3)) = N3.frac (1223490225111758998297882594879249355698996135498295941124911567710075772213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223490225111758998297882594879249355698996135498295941124911567710075772213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223490225111758998297882594879249355698996135498295941124911567710075772213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH3)) = q11EdgeS005G010082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F01AtanDown ^ 2) 2 3 q11EdgeS005G010082F01AtanH3 q11EdgeS005G010082F01AtanH2 q11EdgeS005G010082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3c3bc231a1f4bbe4 : q11EdgeS005G010082F01AtanH1 = N3.frac (2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanH1_exact : hsum (-q11EdgeS005G010082F01AtanDown ^ 2) 1 5 = q11EdgeS005G010082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge8 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (-1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F01AtanH1 = N3.frac (2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c3bc231a1f4bbe4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F01AtanH2 = N3.frac (1223490225111758998297882594879249355698996135498295941124911567710075772213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ea79237591c41b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1293216046565035855249 : Int) * (1223490225111758998297882594879249355698996135498295941124911567710075772213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1582237191929994725618522741731978326488491396098901010351432465569305223302248566224966564396037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH2) = N3.frac (-1582237191929994725618522741731978326488491396098901010351432465569305223302248566224966564396037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1582237191929994725618522741731978326488491396098901010351432465569305223302248566224966564396037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH2)) = N3.frac (2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH2)) = q11EdgeS005G010082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F01AtanDown ^ 2) 1 4 q11EdgeS005G010082F01AtanH2 q11EdgeS005G010082F01AtanH1 q11EdgeS005G010082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12aef0bb2a83b5e6 : q11EdgeS005G010082F01AtanH0 = N3.frac (8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanH0_exact : hsum (-q11EdgeS005G010082F01AtanDown ^ 2) 0 6 = q11EdgeS005G010082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge8 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (-1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F01AtanH0 = N3.frac (8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12aef0bb2a83b5e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F01AtanH1 = N3.frac (2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c3bc231a1f4bbe4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1293216046565035855249 : Int) * (2465482789296721150440631547884100714039635231925835048278481624569094478053337586710296243847349243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3188401905648443023389367586568225831534497305200058241338123789251431884570100240489022319902690750149992411720097726507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH1) = N3.frac (-3188401905648443023389367586568225831534497305200058241338123789251431884570100240489022319902690750149992411720097726507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3188401905648443023389367586568225831534497305200058241338123789251431884570100240489022319902690750149992411720097726507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH1)) = N3.frac (8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F01AtanDown ^ 2)) * q11EdgeS005G010082F01AtanH1)) = q11EdgeS005G010082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F01AtanDown ^ 2) 0 5 q11EdgeS005G010082F01AtanH1 q11EdgeS005G010082F01AtanH0 q11EdgeS005G010082F01AtanH1_exact hBridge33
theorem q11EdgeS005G010082F01AtanP0_exact : (q11EdgeS005G010082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G010082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4d2aeb75d2618a3 : q11EdgeS005G010082F01AtanP1 = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanP1_exact : (q11EdgeS005G010082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G010082F01AtanP1 = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4d2aeb75d2618a3
  have hBridge2 : q11EdgeS005G010082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge10 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1293216046565035855249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F01AtanP0 * (q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1293216046565035855249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1293216046565035855249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F01AtanP0 * (q11EdgeS005G010082F01AtanDown ^ 2)) = q11EdgeS005G010082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01AtanDown ^ 2) 0 q11EdgeS005G010082F01AtanP0 q11EdgeS005G010082F01AtanP1 q11EdgeS005G010082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a29d077ab35cc1fc : q11EdgeS005G010082F01AtanP2 = N3.frac (1672407743093300985465945768624968880852001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanP2_exact : (q11EdgeS005G010082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G010082F01AtanP2 = N3.frac (1672407743093300985465945768624968880852001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a29d077ab35cc1fc
  have hBridge2 : q11EdgeS005G010082F01AtanP1 = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4d2aeb75d2618a3
  have hBridge3 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge10 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1293216046565035855249 : Int) * (1293216046565035855249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1672407743093300985465945768624968880852001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F01AtanP1 * (q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (1672407743093300985465945768624968880852001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1672407743093300985465945768624968880852001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1672407743093300985465945768624968880852001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F01AtanP1 * (q11EdgeS005G010082F01AtanDown ^ 2)) = q11EdgeS005G010082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01AtanDown ^ 2) 1 q11EdgeS005G010082F01AtanP1 q11EdgeS005G010082F01AtanP2 q11EdgeS005G010082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a83ac52d13698bfa : q11EdgeS005G010082F01AtanP3 = N3.frac (2162784529767872848955947049676938299108131806736266764828003249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanP3_exact : (q11EdgeS005G010082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G010082F01AtanP3 = N3.frac (2162784529767872848955947049676938299108131806736266764828003249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a83ac52d13698bfa
  have hBridge2 : q11EdgeS005G010082F01AtanP2 = N3.frac (1672407743093300985465945768624968880852001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a29d077ab35cc1fc
  have hBridge3 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge10 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1672407743093300985465945768624968880852001 : Int) * (1293216046565035855249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2162784529767872848955947049676938299108131806736266764828003249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F01AtanP2 * (q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (2162784529767872848955947049676938299108131806736266764828003249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2162784529767872848955947049676938299108131806736266764828003249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2162784529767872848955947049676938299108131806736266764828003249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F01AtanP2 * (q11EdgeS005G010082F01AtanDown ^ 2)) = q11EdgeS005G010082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01AtanDown ^ 2) 2 q11EdgeS005G010082F01AtanP2 q11EdgeS005G010082F01AtanP3 q11EdgeS005G010082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd9d6fc9a8b67502 : q11EdgeS005G010082F01AtanP4 = N3.frac (2796947659158428630054261406421885462497550662542677699761928302596938622183665704001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanP4_exact : (q11EdgeS005G010082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G010082F01AtanP4 = N3.frac (2796947659158428630054261406421885462497550662542677699761928302596938622183665704001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd9d6fc9a8b67502
  have hBridge2 : q11EdgeS005G010082F01AtanP3 = N3.frac (2162784529767872848955947049676938299108131806736266764828003249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a83ac52d13698bfa
  have hBridge3 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge10 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2162784529767872848955947049676938299108131806736266764828003249 : Int) * (1293216046565035855249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2796947659158428630054261406421885462497550662542677699761928302596938622183665704001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F01AtanP3 * (q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (2796947659158428630054261406421885462497550662542677699761928302596938622183665704001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2796947659158428630054261406421885462497550662542677699761928302596938622183665704001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2796947659158428630054261406421885462497550662542677699761928302596938622183665704001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F01AtanP3 * (q11EdgeS005G010082F01AtanDown ^ 2)) = q11EdgeS005G010082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01AtanDown ^ 2) 3 q11EdgeS005G010082F01AtanP3 q11EdgeS005G010082F01AtanP4 q11EdgeS005G010082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7d89401a12de13d : q11EdgeS005G010082F01AtanP5 = N3.frac (3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanP5_exact : (q11EdgeS005G010082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G010082F01AtanP5 = N3.frac (3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7d89401a12de13d
  have hBridge2 : q11EdgeS005G010082F01AtanP4 = N3.frac (2796947659158428630054261406421885462497550662542677699761928302596938622183665704001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd9d6fc9a8b67502
  have hBridge3 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge10 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2796947659158428630054261406421885462497550662542677699761928302596938622183665704001 : Int) * (1293216046565035855249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F01AtanP4 * (q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F01AtanP4 * (q11EdgeS005G010082F01AtanDown ^ 2)) = q11EdgeS005G010082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01AtanDown ^ 2) 4 q11EdgeS005G010082F01AtanP4 q11EdgeS005G010082F01AtanP5 q11EdgeS005G010082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2592e325b2dda74c : q11EdgeS005G010082F01AtanP6 = N3.frac (4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanP6_exact : (q11EdgeS005G010082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G010082F01AtanP6 = N3.frac (4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2592e325b2dda74c
  have hBridge2 : q11EdgeS005G010082F01AtanP5 = N3.frac (3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7d89401a12de13d
  have hBridge3 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35961313193 : Int) * (-35961313193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1293216046565035855249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F01AtanDown ^ 2) = (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanDown) := pow_two q11EdgeS005G010082F01AtanDown
  have hBridge10 : (q11EdgeS005G010082F01AtanDown ^ 2) = N3.frac (1293216046565035855249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3617057594226194473211239970032946744730567385711545415316004543867445698832328129628686835064114716151249 : Int) * (1293216046565035855249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F01AtanP5 * (q11EdgeS005G010082F01AtanDown ^ 2)) = N3.frac (4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F01AtanP5 * (q11EdgeS005G010082F01AtanDown ^ 2)) = q11EdgeS005G010082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F01AtanDown ^ 2) 5 q11EdgeS005G010082F01AtanP5 q11EdgeS005G010082F01AtanP6 q11EdgeS005G010082F01AtanP5_exact hBridge19
def q11EdgeS005G010082F01AtanSeries : QI := ⟨((-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709 : Rat) / (3465 * 2 ^ 520)), ((-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G010082F01AtanShifted : QI := ⟨((488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651 : Rat) / (330448150634765625 * 2 ^ 520)), ((97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS005G010082F01AtanPositive : QI := ⟨((258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127 : Rat) / (66089630126953125 * 2 ^ 520)), ((1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G010082F01AtanValue : QI := ⟨((1253271387423 : Rat) / 1099511627776), ((1253271387425 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6cca9ff1a889c847 : q11EdgeS005G010082F01AtanSeries.lo = N3.frac (-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bd00041e35babd3 : q11EdgeS005G010082F01AtanSeries.hi = N3.frac (-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanSeries_exact : atser q11EdgeS005G010082F01AtanRatio = q11EdgeS005G010082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082F01AtanRatio q11EdgeS005G010082F01AtanDown q11EdgeS005G010082F01AtanUp q11EdgeS005G010082F01AtanH0 q11EdgeS005G010082F01AtanP6 q11EdgeS005G010082F01AtanSeries
    q11EdgeS005G010082F01AtanDown_exact q11EdgeS005G010082F01AtanUp_exact q11EdgeS005G010082F01AtanH0_exact q11EdgeS005G010082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F01AtanDown = N3.frac (-35961313193) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F01AtanUp = N3.frac (-4495164149) (137438953472) := by simp only [q11EdgeS005G010082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F01AtanH0 = N3.frac (8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12aef0bb2a83b5e6
  have hBridge7 : q11EdgeS005G010082F01AtanP6 = N3.frac (4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2592e325b2dda74c
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-35961313193 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-35961313193 : Int) * (8944307425665489820134370563403867918720896074848059413716896546624092578403784639151232126795774895175254498473849966821333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-321649040628832245873605337174486358372727211701215434464945276949129120051405407425039948203546348554524071643100259177354614686746269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanH0) = N3.frac (-321649040628832245873605337174486358372727211701215434464945276949129120051405407425039948203546348554524071643100259177354614686746269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G010082F01AtanDown) = N3.frac (35961313193) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-35961313193) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (35961313193 : Int) * (4677636922203238877511780875332675874856374884502948285402940362894875205805362519301776842388414192366769630131021852354556001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (168213966362491248873194916605026045202465371114229725423257488593163683410616973355514704710524360926307552594822446457649192832418621193 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G010082F01AtanDown) * q11EdgeS005G010082F01AtanP6) = N3.frac (168213966362491248873194916605026045202465371114229725423257488593163683410616973355514704710524360926307552594822446457649192832418621193) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (168213966362491248873194916605026045202465371114229725423257488593163683410616973355514704710524360926307552594822446457649192832418621193 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12939535874037788374861147431155849630958874701094594263327499122551052570047459488885746516194181609715965584217111265973014833262970861 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G010082F01AtanDown) * q11EdgeS005G010082F01AtanP6) / (13 : Rat)) = N3.frac (12939535874037788374861147431155849630958874701094594263327499122551052570047459488885746516194181609715965584217111265973014833262970861) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-321649040628832245873605337174486358372727211701215434464945276949129120051405407425039948203546348554524071643100259177354614686746269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (12939535874037788374861147431155849630958874701094594263327499122551052570047459488885746516194181609715965584217111265973014833262970861 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanH0) - (((-q11EdgeS005G010082F01AtanDown) * q11EdgeS005G010082F01AtanP6) / (13 : Rat))) = N3.frac (-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-321649040628832245873605337174486358372727211701215434464945276949129120051405407425039948203546348554524071643100259177354614686746269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (12939535874037788374861147431155849630958874701094594263327499122551052570047459488885746516194181609715965584217111265973014833262970861 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-388849830070470182198254647703861326832768042725950622300162483618172931847626486784076051920682436276881854333107587601384998978293226114253515046823345223979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanH0) + (((-q11EdgeS005G010082F01AtanDown) * q11EdgeS005G010082F01AtanP6) / (13 : Rat))) = N3.frac (-388849830070470182198254647703861326832768042725950622300162483618172931847626486784076051920682436276881854333107587601384998978293226114253515046823345223979) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-4495164149 : Int) * 1099511627776 - (-35961313193 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G010082F01AtanUp - q11EdgeS005G010082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-388849830070470182198254647703861326832768042725950622300162483618172931847626486784076051920682436276881854333107587601384998978293226114253515046823345223979 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanH0) + (((-q11EdgeS005G010082F01AtanDown) * q11EdgeS005G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F01AtanUp - q11EdgeS005G010082F01AtanDown)) = N3.frac (-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G010082F01AtanSeries.lo = N3.frac (-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cca9ff1a889c847
  have hBridge53 : q11EdgeS005G010082F01AtanSeries.hi = N3.frac (-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bd00041e35babd3
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanH0) - (((-q11EdgeS005G010082F01AtanDown) * q11EdgeS005G010082F01AtanP6) / (13 : Rat))) = q11EdgeS005G010082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G010082F01AtanDown * q11EdgeS005G010082F01AtanH0) + (((-q11EdgeS005G010082F01AtanDown) * q11EdgeS005G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F01AtanUp - q11EdgeS005G010082F01AtanDown)) = q11EdgeS005G010082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_390fdbb77ec03afe : q11EdgeS005G010082F01AtanShifted.lo = N3.frac (488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f90c057377db457 : q11EdgeS005G010082F01AtanShifted.hi = N3.frac (97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanShifted_exact : atanS q11EdgeS005G010082F01AtanReduced = q11EdgeS005G010082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082F01AtanReduced q11EdgeS005G010082F01AtanRatio q11EdgeS005G010082F01AtanIndex q11EdgeS005G010082F01AtanSeries q11EdgeS005G010082F01AtanShifted
    q11EdgeS005G010082F01AtanIndex_exact q11EdgeS005G010082F01AtanRatio_exact q11EdgeS005G010082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F01AtanSeries.lo = N3.frac (-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cca9ff1a889c847
  have hBridge9 : q11EdgeS005G010082F01AtanSeries.hi = N3.frac (-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bd00041e35babd3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-388849830070470182287925631310943200270555794423860660242707485296758470092486055703354846231111330534860077690333266156716640476917807187446507841335733290709 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G010082F01AtanSeries.lo) = N3.frac (488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-388849830059653323471409734622124092431534721476531729735828358580445952982524573709065564046965575629766854653038787285049325029960498878524781138237049764139 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G010082F01AtanSeries.hi) = N3.frac (97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082F01AtanShifted.lo = N3.frac (488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_390fdbb77ec03afe
  have hBridge21 : q11EdgeS005G010082F01AtanShifted.hi = N3.frac (97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f90c057377db457
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G010082F01AtanSeries.lo) = q11EdgeS005G010082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G010082F01AtanSeries.hi) = q11EdgeS005G010082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b4562caf3617c4dd : q11EdgeS005G010082F01AtanPositive.lo = N3.frac (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8e00a9d50e83492 : q11EdgeS005G010082F01AtanPositive.hi = N3.frac (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F01AtanPositive_exact : atanP q11EdgeS005G010082F01AtanMagnitude = q11EdgeS005G010082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082F01AtanMagnitude q11EdgeS005G010082F01AtanReduced q11EdgeS005G010082F01AtanShifted q11EdgeS005G010082F01AtanPositive
    q11EdgeS005G010082F01AtanReduced_exact q11EdgeS005G010082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F01AtanMagnitude = N3.frac (28163770494652000608781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12948984616150000000000 < (28163770494652000608781 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G010082F01AtanShifted.lo = N3.frac (488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_390fdbb77ec03afe
  have hBridge24 : q11EdgeS005G010082F01AtanShifted.hi = N3.frac (97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f90c057377db457
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) - (97759869279961653891710486858132095222221014692331131579078166105900612695514811254544606853095219319544461606972843061063546494988973549277371296762569786922613377862387137 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F01AtanShifted.hi) = N3.frac (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (488799346398776693413667832827819881898551360990481661517846577812121510425459818493360523989694255890382491215221151866123484150889858963478317613258097289336493278623310651 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F01AtanShifted.lo) = N3.frac (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G010082F01AtanPositive.lo = N3.frac (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4562caf3617c4dd
  have hBridge46 : q11EdgeS005G010082F01AtanPositive.hi = N3.frac (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8e00a9d50e83492
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F01AtanShifted.hi) = q11EdgeS005G010082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F01AtanShifted.lo) = q11EdgeS005G010082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G010082F01AtanValue_exact : atanI q11EdgeS005G010082F01AtanArgument = q11EdgeS005G010082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082F01AtanArgument q11EdgeS005G010082F01AtanMagnitude q11EdgeS005G010082F01AtanPositive q11EdgeS005G010082F01AtanValue
    q11EdgeS005G010082F01AtanMagnitude_exact q11EdgeS005G010082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F01AtanArgument = N3.frac (28163770494652000608781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12948984616150000000000 ≤ (28163770494652000608781 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F01AtanPositive.lo = N3.frac (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4562caf3617c4dd
  have hBridge10 : q11EdgeS005G010082F01AtanPositive.hi = N3.frac (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8e00a9d50e83492
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1253271387423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 135539419816036252419033180929130981171871496789415328760317797577725216922034031834286748337204482222089894261794822903451375215663035993050793534143348454929320960487063552 rfl
  have hInt13 : (258568945773276760415565953570566342576693336291236969311503100458293497368865214170203176957672278395635181869917204545247672204391520226216532887523813969131000771862936127 : Int) * 1099511627776 < ((1253271387423 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91306549311166379172880865061021640076741797001369061150874294231336855168809914819123869060980675868466552948245090017487380662966821745544873427800408345070679039512936447 rfl
  have hBridge14 : (rdn q11EdgeS005G010082F01AtanPositive.lo) = N3.frac (1253271387423) 1099511627776 := root129_rdn_cert (1253271387423 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1253271387425 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 677697115965458815857358380726315504281454106183363658973787667125989486888346525629481190146028233741068056604265704689105701187676729318614269859423352723461545326295384063 rfl
  have hInt17 : (1292844728867415378128385518543852372885818245077112658466275087353618649644220110925604946866414331351850991604183715117696520526263607737014672205139567934396469144051899589 : Int) * 1099511627776 ≤ (1253271387425 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 456532729670554342102211849224447601961612362770558290582172791919320873565873207637571896844897556711714179445933859915588078205472559374364064950295431276538454673704615936 rfl
  have hBridge18 : (rup q11EdgeS005G010082F01AtanPositive.hi) = N3.frac (1253271387425) 1099511627776 := root129_rup_cert (1253271387425 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082F01AtanValue.lo = N3.frac (1253271387423) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082F01AtanValue.hi = N3.frac (1253271387425) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1253271387423 : Int) * 1099511627776 = (1253271387423 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082F01AtanPositive.lo) = q11EdgeS005G010082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1253271387425 : Int) * 1099511627776 = (1253271387425 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082F01AtanPositive.hi) = q11EdgeS005G010082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082F01 : EV := ⟨⟨((1426269549409 : Rat) / 1099511627776), ((1426269549415 : Rat) / 1099511627776)⟩, ⟨((275086843239 : Rat) / 274877906944), ((1100347372957 : Rat) / 1099511627776)⟩, ⟨((1253271387423 : Rat) / 1099511627776), ((1253271387425 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G010082F01AtU_exact : edge q11EdgeS005G010082F01U q11EdgeS005G010082Y = q11EdgeS005G010082F01 := by
  refine q11Edge082_exact q11EdgeS005G010082F01U q11EdgeS005G010082Y q11EdgeS005G010082F01LogArgument q11EdgeS005G010082F01AtanArgument q11EdgeS005G010082F01LogValue q11EdgeS005G010082F01AtanValue q11EdgeS005G010082F01
    q11EdgeS005G010082F01LogArgument_exact q11EdgeS005G010082F01AtanArgument_exact q11EdgeS005G010082F01LogValue_exact q11EdgeS005G010082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F01U = N3.frac (28163770494652000608781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (28163770494652000608781 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082F01LogValue.lo = N3.frac (275086843239) (137438953472) := by simp only [q11EdgeS005G010082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082F01LogValue.hi = N3.frac (1100347372957) (549755813888) := by simp only [q11EdgeS005G010082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (275086843239 : Int) * (274877906944 : Int) = (275086843239 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.lo) = N3.frac (275086843239) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1100347372957 : Int) * (1099511627776 : Int) = (1100347372957 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.hi) = N3.frac (1100347372957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082F01AtanValue.lo = N3.frac (1253271387423) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082F01AtanValue.hi = N3.frac (1253271387425) (1099511627776) := by simp only [q11EdgeS005G010082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((275086843239 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (208936295 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.lo) - (1 : Rat)) = N3.frac (208936295) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (626438583605863605423608692736000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (28163770494652000608781 : Int) * (208936295 : Int) * (626438583605863605423608692736000 : Int) = (1176886772076581264307289321279 : Int) * 11394851455513409845000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.lo) - (1 : Rat))) = N3.frac (1176886772076581264307289321279) (626438583605863605423608692736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (1253271387423 : Int) * (19576205737683237669487771648 : Int) = (25357174868127177488564765625 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082F01AtanValue.lo) = N3.frac (25357174868127177488564765625) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (626438583605863605423608692736000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (626438583605863605423608692736000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1176886772076581264307289321279 : Int) * 19576205737683237669487771648 + (25357174868127177488564765625 : Int) * 626438583605863605423608692736000) * (626438583605863605423608692736000 : Int) = (812606482552146260898379789321279 : Int) * 626438583605863605423608692736000 * 19576205737683237669487771648 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F01AtanValue.lo)) = N3.frac (812606482552146260898379789321279) (626438583605863605423608692736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1100347372957 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (835745181 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.hi) - (1 : Rat)) = N3.frac (835745181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (12528771672117272108472173854720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (28163770494652000608781 : Int) * (835745181 : Int) * (12528771672117272108472173854720000 : Int) = (23537735469695395780797787034361 : Int) * 11394851455513409845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.hi) - (1 : Rat))) = N3.frac (23537735469695395780797787034361) (12528771672117272108472173854720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (1253271387425 : Int) * (19576205737683237669487771648 : Int) = (25357174868167643065490234375 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082F01AtanValue.hi) = N3.frac (25357174868167643065490234375) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12528771672117272108472173854720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (12528771672117272108472173854720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((23537735469695395780797787034361 : Int) * 19576205737683237669487771648 + (25357174868167643065490234375 : Int) * 12528771672117272108472173854720000) * (12528771672117272108472173854720000 : Int) = (16252129651096986957694547787034361 : Int) * 12528771672117272108472173854720000 * 19576205737683237669487771648 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F01AtanValue.hi)) = N3.frac (16252129651096986957694547787034361) (12528771672117272108472173854720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (626438583605863605423608692736000 : Nat) := by decide +kernel
  have hInt79 : (1426269549409 : Int) * 626438583605863605423608692736000 ≤ (812606482552146260898379789321279 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (812606482552146260898379789321279 : Int) * 1099511627776 < ((1426269549409 : Int)+1) * 626438583605863605423608692736000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F01AtanValue.lo))) = N3.frac (1426269549409) 1099511627776 := root129_rdn_cert (1426269549409 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12528771672117272108472173854720000 : Nat) := by decide +kernel
  have hInt83 : ((1426269549415 : Int)-1) * 12528771672117272108472173854720000 < (16252129651096986957694547787034361 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (16252129651096986957694547787034361 : Int) * 1099511627776 ≤ (1426269549415 : Int) * 12528771672117272108472173854720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F01AtanValue.hi))) = N3.frac (1426269549415) 1099511627776 := root129_rup_cert (1426269549415 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082F01.g.lo = N3.frac (1426269549409) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1426269549409 : Int) * 1099511627776 = (1426269549409 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F01AtanValue.lo))) = q11EdgeS005G010082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082F01.g.hi = N3.frac (1426269549415) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1426269549415 : Int) * 1099511627776 = (1426269549415 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F01AtanValue.hi))) = q11EdgeS005G010082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082F01.l.lo = N3.frac (275086843239) (274877906944) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (275086843239 : Int) * 274877906944 = (275086843239 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.lo) = q11EdgeS005G010082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082F01.l.hi = N3.frac (1100347372957) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1100347372957 : Int) * 1099511627776 = (1100347372957 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F01LogValue.hi) = q11EdgeS005G010082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082F01.a.lo = N3.frac (1253271387423) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1253271387423 : Int) * 1099511627776 = (1253271387423 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082F01AtanValue.lo = q11EdgeS005G010082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082F01.a.hi = N3.frac (1253271387425) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1253271387425 : Int) * 1099511627776 = (1253271387425 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082F01AtanValue.hi = q11EdgeS005G010082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082F01_exact : edge (q11EdgeS005G010082X + frequencyEdge 1) q11EdgeS005G010082Y = q11EdgeS005G010082F01 := by
  rw [q11EdgeS005G010082F01U_exact]
  exact q11EdgeS005G010082F01AtU_exact

end Li2Lean.P0.Q11Data
end
