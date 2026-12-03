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

def q11EdgeS005G010082F02U : Rat := ((39558621950165410453781 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082F02LogArgument : Rat := ((1732560773185397984556250914804120036337195961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082F02AtanArgument : Rat := ((39558621950165410453781 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082F02U_exact : q11EdgeS005G010082X + frequencyEdge 2 = q11EdgeS005G010082F02U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 2 + (5 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (39558621950165410453781 : Int) * 11394851455513409845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X + frequencyEdge 2) = N3.frac (39558621950165410453781) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082F02U = N3.frac (39558621950165410453781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39558621950165410453781 : Int) * 11394851455513409845000 = (39558621950165410453781 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X + frequencyEdge 2) = q11EdgeS005G010082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082F02LogArgument_exact : q11EdgeS005G010082F02U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082F02LogArgument := by
  have hBridge1 : q11EdgeS005G010082F02U = N3.frac (39558621950165410453781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39558621950165410453781 : Int) * (39558621950165410453781 : Int) * (129842639693216074863882738618942924025000000 : Int) = (1564884570596108621715428414804120036337195961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F02U * q11EdgeS005G010082F02U) = N3.frac (1564884570596108621715428414804120036337195961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02U ^ 2) = (q11EdgeS005G010082F02U * q11EdgeS005G010082F02U) := pow_two q11EdgeS005G010082F02U
  have hBridge8 : (q11EdgeS005G010082F02U ^ 2) = N3.frac (1564884570596108621715428414804120036337195961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1564884570596108621715428414804120036337195961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (1732560773185397984556250914804120036337195961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082F02U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (1732560773185397984556250914804120036337195961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082F02LogArgument = N3.frac (1732560773185397984556250914804120036337195961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1732560773185397984556250914804120036337195961 : Int) * 129842639693216074863882738618942924025000000 = (1732560773185397984556250914804120036337195961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082F02U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082F02AtanArgument_exact : q11EdgeS005G010082F02U / q11EdgeS005G010082Y = q11EdgeS005G010082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G010082F02U = N3.frac (39558621950165410453781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (39558621950165410453781 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (39558621950165410453781 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F02U / q11EdgeS005G010082Y) = N3.frac (39558621950165410453781) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082F02AtanArgument = N3.frac (39558621950165410453781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (39558621950165410453781 : Int) * 12948984616150000000000 = (39558621950165410453781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F02U / q11EdgeS005G010082Y) = q11EdgeS005G010082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082F02LogK : Int := 4
def q11EdgeS005G010082F02LogDown : Rat := ((916961254237 : Rat) / 1099511627776)
def q11EdgeS005G010082F02LogUp : Rat := ((458480627119 : Rat) / 549755813888)
def q11EdgeS005G010082F02LogY : Rat := ((-182550373539 : Rat) / 2016472882013)
theorem q11EdgeS005G010082F02LogK_exact : logRed q11EdgeS005G010082F02LogArgument = q11EdgeS005G010082F02LogK := by
  have hBridge1 : q11EdgeS005G010082F02LogArgument = N3.frac (1732560773185397984556250914804120036337195961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-63698978411887492985941567986175329452650359 : Int) * 1732560773185397984556250914804120036337195961 + (849970021783113074281804484868540221243499112 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082F02LogArgument.num = (1732560773185397984556250914804120036337195961 : Int) ∧ q11EdgeS005G010082F02LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-63698978411887492985941567986175329452650359) (849970021783113074281804484868540221243499112) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1732560773185397984556250914804120036337195961 := by decide +kernel
  have hInt6 : (1732560773185397984556250914804120036337195961 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1732560773185397984556250914804120036337195961 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 129842639693216074863882738618942924025000000 := by decide +kernel
  have hInt9 : (129842639693216074863882738618942924025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 129842639693216074863882738618942924025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2077482235091457197822123817903086784400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1732560773185397984556250914804120036337195961 : Int) * 1 * (2077482235091457197822123817903086784400000000 : Int) = (1732560773185397984556250914804120036337195961 : Int) * 129842639693216074863882738618942924025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F02LogArgument / pow2z (4 : Int)) = N3.frac (1732560773185397984556250914804120036337195961) (2077482235091457197822123817903086784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2077482235091457197822123817903086784400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1732560773185397984556250914804120036337195961 : Int) * 3 ≤ (4 : Int) * 2077482235091457197822123817903086784400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2077482235091457197822123817903086784400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2077482235091457197822123817903086784400000000 ≤ (1732560773185397984556250914804120036337195961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 146 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1732560773185397984556250914804120036337195961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G010082F02LogDown_exact : rdn (q11EdgeS005G010082F02LogArgument / pow2z q11EdgeS005G010082F02LogK) = q11EdgeS005G010082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogArgument = N3.frac (1732560773185397984556250914804120036337195961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2077482235091457197822123817903086784400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1732560773185397984556250914804120036337195961 : Int) * 1 * (2077482235091457197822123817903086784400000000 : Int) = (1732560773185397984556250914804120036337195961 : Int) * 129842639693216074863882738618942924025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F02LogArgument / pow2z q11EdgeS005G010082F02LogK) = N3.frac (1732560773185397984556250914804120036337195961) (2077482235091457197822123817903086784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2077482235091457197822123817903086784400000000 : Nat) := by decide +kernel
  have hInt17 : (916961254237 : Int) * 2077482235091457197822123817903086784400000000 ≤ (1732560773185397984556250914804120036337195961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1732560773185397984556250914804120036337195961 : Int) * 1099511627776 < ((916961254237 : Int)+1) * 2077482235091457197822123817903086784400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082F02LogArgument / pow2z q11EdgeS005G010082F02LogK)) = N3.frac (916961254237) 1099511627776 := root129_rdn_cert (916961254237 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F02LogDown = N3.frac (916961254237) (1099511627776) := by simp only [q11EdgeS005G010082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (916961254237 : Int) * 1099511627776 = (916961254237 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082F02LogArgument / pow2z q11EdgeS005G010082F02LogK)) = q11EdgeS005G010082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F02LogUp_exact : rup (q11EdgeS005G010082F02LogArgument / pow2z q11EdgeS005G010082F02LogK) = q11EdgeS005G010082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogArgument = N3.frac (1732560773185397984556250914804120036337195961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2077482235091457197822123817903086784400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1732560773185397984556250914804120036337195961 : Int) * 1 * (2077482235091457197822123817903086784400000000 : Int) = (1732560773185397984556250914804120036337195961 : Int) * 129842639693216074863882738618942924025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F02LogArgument / pow2z q11EdgeS005G010082F02LogK) = N3.frac (1732560773185397984556250914804120036337195961) (2077482235091457197822123817903086784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2077482235091457197822123817903086784400000000 : Nat) := by decide +kernel
  have hInt17 : ((916961254238 : Int)-1) * 2077482235091457197822123817903086784400000000 < (1732560773185397984556250914804120036337195961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1732560773185397984556250914804120036337195961 : Int) * 1099511627776 ≤ (916961254238 : Int) * 2077482235091457197822123817903086784400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082F02LogArgument / pow2z q11EdgeS005G010082F02LogK)) = N3.frac (916961254238) 1099511627776 := root129_rup_cert (916961254238 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F02LogUp = N3.frac (458480627119) (549755813888) := by simp only [q11EdgeS005G010082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (916961254238 : Int) * 549755813888 = (458480627119 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082F02LogArgument / pow2z q11EdgeS005G010082F02LogK)) = q11EdgeS005G010082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F02LogY_exact : logCoordinate q11EdgeS005G010082F02LogDown = q11EdgeS005G010082F02LogY := by
  have hBridge1 : q11EdgeS005G010082F02LogDown = N3.frac (916961254237) (1099511627776) := by simp only [q11EdgeS005G010082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((916961254237 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-182550373539 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082F02LogDown - (1 : Rat)) = N3.frac (-182550373539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((916961254237 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2016472882013 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F02LogDown + (1 : Rat)) = N3.frac (2016472882013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-182550373539 : Int) * 1099511627776 * (2016472882013 : Int) = (-182550373539 : Int) * 1099511627776 * (2016472882013 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082F02LogDown - (1 : Rat)) / (q11EdgeS005G010082F02LogDown + (1 : Rat))) = N3.frac (-182550373539) (2016472882013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082F02LogDown = ((q11EdgeS005G010082F02LogDown - (1 : Rat)) / (q11EdgeS005G010082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082F02LogDown = N3.frac (-182550373539) (2016472882013) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-182550373539 : Int) * 2016472882013 = (-182550373539 : Int) * 2016472882013 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082F02LogDown = q11EdgeS005G010082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082F02LogH0 : Rat := ((429116543193020622643940345207196667937295463865315595685004440738453070045616749795837947641020215623467329723098857652115948 : Rat) / 427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865)
def q11EdgeS005G010082F02LogH1 : Rat := ((105765173266649737691485906814008506600341879884418208177746318164229269199232347442554164257392194369 : Rat) / 315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755)
def q11EdgeS005G010082F02LogH2 : Rat := ((5207103459655703871512525531815180682412148675531333655853880807098618121568 : Rat) / 25883025777527786063707881564730910787957568790119265514771452185872502381465)
def q11EdgeS005G010082F02LogH3 : Rat := ((183037567252718502572882738422904410416877770932455 : Rat) / 1273093406073385827117737305365746854904849974431197)
def q11EdgeS005G010082F02LogH4 : Rat := ((45027713472745012290714548 : Rat) / 402550125505487607674284731)
def q11EdgeS005G010082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F02LogP1 : Rat := ((33324638879228431384521 : Rat) / 4066162883893814218932169)
def q11EdgeS005G010082F02LogP2 : Rat := ((1110531556430983163436636811681352180958399441 : Rat) / 16533680598355660092438146822931777336426623044561)
def q11EdgeS005G010082F02LogP3 : Rat := ((37008063082050004269444748872964061620205927917734196756011782452761 : Rat) / 67228638383189054710929562505794573475214464389920170168237538145123382809)
def q11EdgeS005G010082F02LogP4 : Rat := ((1233280337829021942387927658932592824959430532414575725386605471661612799790792248509112481 : Rat) / 273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721)
def q11EdgeS005G010082F02LogP5 : Rat := ((41098621895004999010917642256779497506925442770220273286683281708879574815632334873142625422591160061119751306601 : Rat) / 1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849)
def q11EdgeS005G010082F02LogP6 : Rat := ((1369596733084992461039963683235567496564792297508885629241333169290057891622793799817868965638983058318086672070863837712825065196523121 : Rat) / 4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481)
theorem q11EdgeS005G010082F02LogH6_exact : hsum (q11EdgeS005G010082F02LogY ^ 2) 6 0 = q11EdgeS005G010082F02LogH6 := by
  have hBridge1 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge8 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082F02LogH5_exact : hsum (q11EdgeS005G010082F02LogY ^ 2) 5 1 = q11EdgeS005G010082F02LogH5 := by
  have hBridge1 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge8 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33324638879228431384521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4066162883893814218932169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH6)) = q11EdgeS005G010082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 5 0 q11EdgeS005G010082F02LogH6 q11EdgeS005G010082F02LogH5 q11EdgeS005G010082F02LogH6_exact hBridge32
theorem q11EdgeS005G010082F02LogH4_exact : hsum (q11EdgeS005G010082F02LogY ^ 2) 4 2 = q11EdgeS005G010082F02LogH4 := by
  have hBridge1 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge8 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogH4 = N3.frac (45027713472745012290714548) (402550125505487607674284731) := by simp only [q11EdgeS005G010082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44727791722831956408253859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33324638879228431384521 : Int) * (1 : Int) * (44727791722831956408253859 : Int) = (33324638879228431384521 : Int) * 4066162883893814218932169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH5) = N3.frac (33324638879228431384521) (44727791722831956408253859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44727791722831956408253859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (402550125505487607674284731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44727791722831956408253859 + (33324638879228431384521 : Int) * 9) * (402550125505487607674284731 : Int) = (45027713472745012290714548 : Int) * 9 * 44727791722831956408253859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH5)) = N3.frac (45027713472745012290714548) (402550125505487607674284731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (402550125505487607674284731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (402550125505487607674284731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45027713472745012290714548 : Int) * 402550125505487607674284731 = (45027713472745012290714548 : Int) * 402550125505487607674284731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH5)) = q11EdgeS005G010082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 4 1 q11EdgeS005G010082F02LogH5 q11EdgeS005G010082F02LogH4 q11EdgeS005G010082F02LogH5_exact hBridge32
theorem q11EdgeS005G010082F02LogH3_exact : hsum (q11EdgeS005G010082F02LogY ^ 2) 3 3 = q11EdgeS005G010082F02LogH3 := by
  have hBridge1 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge8 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogH3 = N3.frac (183037567252718502572882738422904410416877770932455) (1273093406073385827117737305365746854904849974431197) := by simp only [q11EdgeS005G010082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F02LogH4 = N3.frac (45027713472745012290714548) (402550125505487607674284731) := by simp only [q11EdgeS005G010082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (402550125505487607674284731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (181870486581912261016819615052249550700692853490171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33324638879228431384521 : Int) * (45027713472745012290714548 : Int) * (181870486581912261016819615052249550700692853490171 : Int) = (166725810115177365151874767236408530883559634612 : Int) * 4066162883893814218932169 * 402550125505487607674284731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH4) = N3.frac (166725810115177365151874767236408530883559634612) (181870486581912261016819615052249550700692853490171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (181870486581912261016819615052249550700692853490171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1273093406073385827117737305365746854904849974431197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 181870486581912261016819615052249550700692853490171 + (166725810115177365151874767236408530883559634612 : Int) * 7) * (1273093406073385827117737305365746854904849974431197 : Int) = (183037567252718502572882738422904410416877770932455 : Int) * 7 * 181870486581912261016819615052249550700692853490171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH4)) = N3.frac (183037567252718502572882738422904410416877770932455) (1273093406073385827117737305365746854904849974431197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1273093406073385827117737305365746854904849974431197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1273093406073385827117737305365746854904849974431197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (183037567252718502572882738422904410416877770932455 : Int) * 1273093406073385827117737305365746854904849974431197 = (183037567252718502572882738422904410416877770932455 : Int) * 1273093406073385827117737305365746854904849974431197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH4)) = q11EdgeS005G010082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 3 2 q11EdgeS005G010082F02LogH4 q11EdgeS005G010082F02LogH3 q11EdgeS005G010082F02LogH4_exact hBridge32
theorem q11EdgeS005G010082F02LogH2_exact : hsum (q11EdgeS005G010082F02LogY ^ 2) 2 4 = q11EdgeS005G010082F02LogH2 := by
  have hBridge1 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge8 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogH2 = N3.frac (5207103459655703871512525531815180682412148675531333655853880807098618121568) (25883025777527786063707881564730910787957568790119265514771452185872502381465) := by simp only [q11EdgeS005G010082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F02LogH3 = N3.frac (183037567252718502572882738422904410416877770932455) (1273093406073385827117737305365746854904849974431197) := by simp only [q11EdgeS005G010082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1273093406073385827117737305365746854904849974431197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5176605155505557212741576312946182157591513758023853102954290437174500476293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33324638879228431384521 : Int) * (183037567252718502572882738422904410416877770932455 : Int) * (5176605155505557212741576312946182157591513758023853102954290437174500476293 : Int) = (6099660830029331754189843773799704964126983501496110579918073984823529055 : Int) * 4066162883893814218932169 * 1273093406073385827117737305365746854904849974431197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH3) = N3.frac (6099660830029331754189843773799704964126983501496110579918073984823529055) (5176605155505557212741576312946182157591513758023853102954290437174500476293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5176605155505557212741576312946182157591513758023853102954290437174500476293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25883025777527786063707881564730910787957568790119265514771452185872502381465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5176605155505557212741576312946182157591513758023853102954290437174500476293 + (6099660830029331754189843773799704964126983501496110579918073984823529055 : Int) * 5) * (25883025777527786063707881564730910787957568790119265514771452185872502381465 : Int) = (5207103459655703871512525531815180682412148675531333655853880807098618121568 : Int) * 5 * 5176605155505557212741576312946182157591513758023853102954290437174500476293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH3)) = N3.frac (5207103459655703871512525531815180682412148675531333655853880807098618121568) (25883025777527786063707881564730910787957568790119265514771452185872502381465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25883025777527786063707881564730910787957568790119265514771452185872502381465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25883025777527786063707881564730910787957568790119265514771452185872502381465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5207103459655703871512525531815180682412148675531333655853880807098618121568 : Int) * 25883025777527786063707881564730910787957568790119265514771452185872502381465 = (5207103459655703871512525531815180682412148675531333655853880807098618121568 : Int) * 25883025777527786063707881564730910787957568790119265514771452185872502381465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH3)) = q11EdgeS005G010082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 2 3 q11EdgeS005G010082F02LogH3 q11EdgeS005G010082F02LogH2 q11EdgeS005G010082F02LogH3_exact hBridge32
theorem q11EdgeS005G010082F02LogH1_exact : hsum (q11EdgeS005G010082F02LogY ^ 2) 1 5 = q11EdgeS005G010082F02LogH1 := by
  have hBridge1 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge8 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogH1 = N3.frac (105765173266649737691485906814008506600341879884418208177746318164229269199232347442554164257392194369) (315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755) := by simp only [q11EdgeS005G010082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F02LogH2 = N3.frac (5207103459655703871512525531815180682412148675531333655853880807098618121568) (25883025777527786063707881564730910787957568790119265514771452185872502381465) := by simp only [q11EdgeS005G010082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25883025777527786063707881564730910787957568790119265514771452185872502381465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (105244598739450315662355855702885448477214437249981881123006843480540484753721101340039861341797847585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33324638879228431384521 : Int) * (5207103459655703871512525531815180682412148675531333655853880807098618121568 : Int) * (105244598739450315662355855702885448477214437249981881123006843480540484753721101340039861341797847585 : Int) = (173524842399807343043350370374352707709147544812109018246491561229594815170415367504767638531448928 : Int) * 4066162883893814218932169 * 25883025777527786063707881564730910787957568790119265514771452185872502381465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH2) = N3.frac (173524842399807343043350370374352707709147544812109018246491561229594815170415367504767638531448928) (105244598739450315662355855702885448477214437249981881123006843480540484753721101340039861341797847585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (105244598739450315662355855702885448477214437249981881123006843480540484753721101340039861341797847585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 105244598739450315662355855702885448477214437249981881123006843480540484753721101340039861341797847585 + (173524842399807343043350370374352707709147544812109018246491561229594815170415367504767638531448928 : Int) * 3) * (315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755 : Int) = (105765173266649737691485906814008506600341879884418208177746318164229269199232347442554164257392194369 : Int) * 3 * 105244598739450315662355855702885448477214437249981881123006843480540484753721101340039861341797847585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH2)) = N3.frac (105765173266649737691485906814008506600341879884418208177746318164229269199232347442554164257392194369) (315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105765173266649737691485906814008506600341879884418208177746318164229269199232347442554164257392194369 : Int) * 315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755 = (105765173266649737691485906814008506600341879884418208177746318164229269199232347442554164257392194369 : Int) * 315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH2)) = q11EdgeS005G010082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 1 4 q11EdgeS005G010082F02LogH2 q11EdgeS005G010082F02LogH1 q11EdgeS005G010082F02LogH2_exact hBridge32
theorem q11EdgeS005G010082F02LogH0_exact : hsum (q11EdgeS005G010082F02LogY ^ 2) 0 6 = q11EdgeS005G010082F02LogH0 := by
  have hBridge1 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge8 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F02LogH0 = N3.frac (429116543193020622643940345207196667937295463865315595685004440738453070045616749795837947641020215623467329723098857652115948) (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865) := by simp only [q11EdgeS005G010082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F02LogH1 = N3.frac (105765173266649737691485906814008506600341879884418208177746318164229269199232347442554164257392194369) (315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755) := by simp only [q11EdgeS005G010082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33324638879228431384521 : Int) * (105765173266649737691485906814008506600341879884418208177746318164229269199232347442554164257392194369 : Int) * (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 : Int) = (1174862068370042455904082404463568834979254758762939569656526075881134402448753515186209795797305214958050807706536336654083 : Int) * 4066162883893814218932169 * 315733796218350946987067567108656345431643311749945643369020530441621454261163304020119584025393542755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH1) = N3.frac (1174862068370042455904082404463568834979254758762939569656526075881134402448753515186209795797305214958050807706536336654083) (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 + (1174862068370042455904082404463568834979254758762939569656526075881134402448753515186209795797305214958050807706536336654083 : Int) * 1) * (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 : Int) = (429116543193020622643940345207196667937295463865315595685004440738453070045616749795837947641020215623467329723098857652115948 : Int) * 1 * 427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH1)) = N3.frac (429116543193020622643940345207196667937295463865315595685004440738453070045616749795837947641020215623467329723098857652115948) (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (429116543193020622643940345207196667937295463865315595685004440738453070045616749795837947641020215623467329723098857652115948 : Int) * 427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 = (429116543193020622643940345207196667937295463865315595685004440738453070045616749795837947641020215623467329723098857652115948 : Int) * 427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F02LogY ^ 2) * q11EdgeS005G010082F02LogH1)) = q11EdgeS005G010082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 0 5 q11EdgeS005G010082F02LogH1 q11EdgeS005G010082F02LogH0 q11EdgeS005G010082F02LogH1_exact hBridge32
theorem q11EdgeS005G010082F02LogP0_exact : (q11EdgeS005G010082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F02LogP0 := by
  have hBridge1 : q11EdgeS005G010082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082F02LogP1_exact : (q11EdgeS005G010082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F02LogP1 := by
  have hBridge1 : q11EdgeS005G010082F02LogP1 = N3.frac (33324638879228431384521) (4066162883893814218932169) := by simp only [q11EdgeS005G010082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge10 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (33324638879228431384521 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 1 * 4066162883893814218932169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F02LogP0 * (q11EdgeS005G010082F02LogY ^ 2)) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33324638879228431384521 : Int) * 4066162883893814218932169 = (33324638879228431384521 : Int) * 4066162883893814218932169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F02LogP0 * (q11EdgeS005G010082F02LogY ^ 2)) = q11EdgeS005G010082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 0 q11EdgeS005G010082F02LogP0 q11EdgeS005G010082F02LogP1 q11EdgeS005G010082F02LogP0_exact hBridge19
theorem q11EdgeS005G010082F02LogP2_exact : (q11EdgeS005G010082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F02LogP2 := by
  have hBridge1 : q11EdgeS005G010082F02LogP2 = N3.frac (1110531556430983163436636811681352180958399441) (16533680598355660092438146822931777336426623044561) := by simp only [q11EdgeS005G010082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F02LogP1 = N3.frac (33324638879228431384521) (4066162883893814218932169) := by simp only [q11EdgeS005G010082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge10 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge9.trans hBridge8
  have hInt11 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16533680598355660092438146822931777336426623044561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33324638879228431384521 : Int) * (33324638879228431384521 : Int) * (16533680598355660092438146822931777336426623044561 : Int) = (1110531556430983163436636811681352180958399441 : Int) * 4066162883893814218932169 * 4066162883893814218932169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F02LogP1 * (q11EdgeS005G010082F02LogY ^ 2)) = N3.frac (1110531556430983163436636811681352180958399441) (16533680598355660092438146822931777336426623044561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16533680598355660092438146822931777336426623044561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16533680598355660092438146822931777336426623044561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1110531556430983163436636811681352180958399441 : Int) * 16533680598355660092438146822931777336426623044561 = (1110531556430983163436636811681352180958399441 : Int) * 16533680598355660092438146822931777336426623044561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F02LogP1 * (q11EdgeS005G010082F02LogY ^ 2)) = q11EdgeS005G010082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 1 q11EdgeS005G010082F02LogP1 q11EdgeS005G010082F02LogP2 q11EdgeS005G010082F02LogP1_exact hBridge19
theorem q11EdgeS005G010082F02LogP3_exact : (q11EdgeS005G010082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F02LogP3 := by
  have hBridge1 : q11EdgeS005G010082F02LogP3 = N3.frac (37008063082050004269444748872964061620205927917734196756011782452761) (67228638383189054710929562505794573475214464389920170168237538145123382809) := by simp only [q11EdgeS005G010082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F02LogP2 = N3.frac (1110531556430983163436636811681352180958399441) (16533680598355660092438146822931777336426623044561) := by simp only [q11EdgeS005G010082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge10 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge9.trans hBridge8
  have hInt11 : (16533680598355660092438146822931777336426623044561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (67228638383189054710929562505794573475214464389920170168237538145123382809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1110531556430983163436636811681352180958399441 : Int) * (33324638879228431384521 : Int) * (67228638383189054710929562505794573475214464389920170168237538145123382809 : Int) = (37008063082050004269444748872964061620205927917734196756011782452761 : Int) * 16533680598355660092438146822931777336426623044561 * 4066162883893814218932169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F02LogP2 * (q11EdgeS005G010082F02LogY ^ 2)) = N3.frac (37008063082050004269444748872964061620205927917734196756011782452761) (67228638383189054710929562505794573475214464389920170168237538145123382809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67228638383189054710929562505794573475214464389920170168237538145123382809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (67228638383189054710929562505794573475214464389920170168237538145123382809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37008063082050004269444748872964061620205927917734196756011782452761 : Int) * 67228638383189054710929562505794573475214464389920170168237538145123382809 = (37008063082050004269444748872964061620205927917734196756011782452761 : Int) * 67228638383189054710929562505794573475214464389920170168237538145123382809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F02LogP2 * (q11EdgeS005G010082F02LogY ^ 2)) = q11EdgeS005G010082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 2 q11EdgeS005G010082F02LogP2 q11EdgeS005G010082F02LogP3 q11EdgeS005G010082F02LogP2_exact hBridge19
theorem q11EdgeS005G010082F02LogP4_exact : (q11EdgeS005G010082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F02LogP4 := by
  have hBridge1 : q11EdgeS005G010082F02LogP4 = N3.frac (1233280337829021942387927658932592824959430532414575725386605471661612799790792248509112481) (273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721) := by simp only [q11EdgeS005G010082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F02LogP3 = N3.frac (37008063082050004269444748872964061620205927917734196756011782452761) (67228638383189054710929562505794573475214464389920170168237538145123382809) := by simp only [q11EdgeS005G010082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge10 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge9.trans hBridge8
  have hInt11 : (67228638383189054710929562505794573475214464389920170168237538145123382809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37008063082050004269444748872964061620205927917734196756011782452761 : Int) * (33324638879228431384521 : Int) * (273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721 : Int) = (1233280337829021942387927658932592824959430532414575725386605471661612799790792248509112481 : Int) * 67228638383189054710929562505794573475214464389920170168237538145123382809 * 4066162883893814218932169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F02LogP3 * (q11EdgeS005G010082F02LogY ^ 2)) = N3.frac (1233280337829021942387927658932592824959430532414575725386605471661612799790792248509112481) (273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1233280337829021942387927658932592824959430532414575725386605471661612799790792248509112481 : Int) * 273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721 = (1233280337829021942387927658932592824959430532414575725386605471661612799790792248509112481 : Int) * 273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F02LogP3 * (q11EdgeS005G010082F02LogY ^ 2)) = q11EdgeS005G010082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 3 q11EdgeS005G010082F02LogP3 q11EdgeS005G010082F02LogP4 q11EdgeS005G010082F02LogP3_exact hBridge19
theorem q11EdgeS005G010082F02LogP5_exact : (q11EdgeS005G010082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F02LogP5 := by
  have hBridge1 : q11EdgeS005G010082F02LogP5 = N3.frac (41098621895004999010917642256779497506925442770220273286683281708879574815632334873142625422591160061119751306601) (1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849) := by simp only [q11EdgeS005G010082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F02LogP4 = N3.frac (1233280337829021942387927658932592824959430532414575725386605471661612799790792248509112481) (273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721) := by simp only [q11EdgeS005G010082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge10 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge9.trans hBridge8
  have hInt11 : (273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1233280337829021942387927658932592824959430532414575725386605471661612799790792248509112481 : Int) * (33324638879228431384521 : Int) * (1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849 : Int) = (41098621895004999010917642256779497506925442770220273286683281708879574815632334873142625422591160061119751306601 : Int) * 273362594128442378343781443384118047992764772077875015903913879170235025334340522961142496991682721 * 4066162883893814218932169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F02LogP4 * (q11EdgeS005G010082F02LogY ^ 2)) = N3.frac (41098621895004999010917642256779497506925442770220273286683281708879574815632334873142625422591160061119751306601) (1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41098621895004999010917642256779497506925442770220273286683281708879574815632334873142625422591160061119751306601 : Int) * 1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849 = (41098621895004999010917642256779497506925442770220273286683281708879574815632334873142625422591160061119751306601 : Int) * 1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F02LogP4 * (q11EdgeS005G010082F02LogY ^ 2)) = q11EdgeS005G010082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 4 q11EdgeS005G010082F02LogP4 q11EdgeS005G010082F02LogP5 q11EdgeS005G010082F02LogP4_exact hBridge19
theorem q11EdgeS005G010082F02LogP6_exact : (q11EdgeS005G010082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F02LogP6 := by
  have hBridge1 : q11EdgeS005G010082F02LogP6 = N3.frac (1369596733084992461039963683235567496564792297508885629241333169290057891622793799817868965638983058318086672070863837712825065196523121) (4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481) := by simp only [q11EdgeS005G010082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F02LogP5 = N3.frac (41098621895004999010917642256779497506925442770220273286683281708879574815632334873142625422591160061119751306601) (1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849) := by simp only [q11EdgeS005G010082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge10 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge9.trans hBridge8
  have hInt11 : (1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41098621895004999010917642256779497506925442770220273286683281708879574815632334873142625422591160061119751306601 : Int) * (33324638879228431384521 : Int) * (4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481 : Int) = (1369596733084992461039963683235567496564792297508885629241333169290057891622793799817868965638983058318086672070863837712825065196523121 : Int) * 1111536834090001506981912370916189867798223919757279626273630947175511521151085704625069448948630936125998127052967068351849 * 4066162883893814218932169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F02LogP5 * (q11EdgeS005G010082F02LogY ^ 2)) = N3.frac (1369596733084992461039963683235567496564792297508885629241333169290057891622793799817868965638983058318086672070863837712825065196523121) (4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1369596733084992461039963683235567496564792297508885629241333169290057891622793799817868965638983058318086672070863837712825065196523121 : Int) * 4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481 = (1369596733084992461039963683235567496564792297508885629241333169290057891622793799817868965638983058318086672070863837712825065196523121 : Int) * 4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F02LogP5 * (q11EdgeS005G010082F02LogY ^ 2)) = q11EdgeS005G010082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02LogY ^ 2) 5 q11EdgeS005G010082F02LogP5 q11EdgeS005G010082F02LogP6 q11EdgeS005G010082F02LogP5_exact hBridge19
def q11EdgeS005G010082F02LogPositive : QI := ⟨((2848870422621 : Rat) / 1099511627776), ((2848870422623 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082F02LogPositive_exact : logPos q11EdgeS005G010082F02LogArgument q11EdgeS005G010082F02LogK = q11EdgeS005G010082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082F02LogArgument q11EdgeS005G010082F02LogK q11EdgeS005G010082F02LogDown q11EdgeS005G010082F02LogUp q11EdgeS005G010082F02LogY q11EdgeS005G010082F02LogH0 q11EdgeS005G010082F02LogP6 q11EdgeS005G010082F02LogPositive
    q11EdgeS005G010082F02LogDown_exact q11EdgeS005G010082F02LogUp_exact q11EdgeS005G010082F02LogY_exact q11EdgeS005G010082F02LogH0_exact q11EdgeS005G010082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F02LogDown = N3.frac (916961254237) (1099511627776) := by simp only [q11EdgeS005G010082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F02LogUp = N3.frac (458480627119) (549755813888) := by simp only [q11EdgeS005G010082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F02LogY = N3.frac (-182550373539) (2016472882013) := by simp only [q11EdgeS005G010082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082F02LogH0 = N3.frac (429116543193020622643940345207196667937295463865315595685004440738453070045616749795837947641020215623467329723098857652115948) (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865) := by simp only [q11EdgeS005G010082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F02LogP6 = N3.frac (1369596733084992461039963683235567496564792297508885629241333169290057891622793799817868965638983058318086672070863837712825065196523121) (4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481) := by simp only [q11EdgeS005G010082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (916961254237 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2016472882013 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-182550373539 : Int) * 1 < (0 : Int) * 2016472882013 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082F02LogY) = N3.frac (182550373539) (2016472882013) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182550373539) (2016472882013))
  have hInt18 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-182550373539 : Int) * (429116543193020622643940345207196667937295463865315595685004440738453070045616749795837947641020215623467329723098857652115948 : Int) * (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 : Int) = (-78335385251650342441381671812406360082989431558023638778419857237678396937848669444865319329379364241114284815314573901017954821139099972 : Int) * 2016472882013 * 427941681124650580188036262802733099102316209106552656115347914662571935643167996280651737845222910408509278915392321315461865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0) = N3.frac (-78335385251650342441381671812406360082989431558023638778419857237678396937848669444865319329379364241114284815314573901017954821139099972) (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-78335385251650342441381671812406360082989431558023638778419857237678396937848669444865319329379364241114284815314573901017954821139099972 : Int) * (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 : Int) = (-156670770503300684882763343624812720165978863116047277556839714475356793875697338889730638658758728482228569630629147802035909642278199944 : Int) * 1 * 862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) = N3.frac (-156670770503300684882763343624812720165978863116047277556839714475356793875697338889730638658758728482228569630629147802035909642278199944) (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9113831954836599870290536994348192166472656808567515240845646441854287586471807276844686523297042991480352771980757574211834726492169600406239056916577553738253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (182550373539 : Int) * (1369596733084992461039963683235567496564792297508885629241333169290057891622793799817868965638983058318086672070863837712825065196523121 : Int) * (9113831954836599870290536994348192166472656808567515240845646441854287586471807276844686523297042991480352771980757574211834726492169600406239056916577553738253 : Int) = (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219 : Int) * 2016472882013 * 4519689818857600636280408052656642104938617498949987472908299991066519924857557552723656352702508329043435241051356184852560341096164721927556730481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) = N3.frac (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219) (9113831954836599870290536994348192166472656808567515240845646441854287586471807276844686523297042991480352771980757574211834726492169600406239056916577553738253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2016472882013 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-182550373539 : Int) * (-182550373539 : Int) * (4066162883893814218932169 : Int) = (33324638879228431384521 : Int) * 2016472882013 * 2016472882013 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) = N3.frac (33324638879228431384521) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082F02LogY ^ 2) = (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogY) := pow_two q11EdgeS005G010082F02LogY
  have hBridge39 : (q11EdgeS005G010082F02LogY ^ 2) = N3.frac (33324638879228431384521) (4066162883893814218932169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4066162883893814218932169 - (33324638879228431384521 : Int) * 1) * (4066162883893814218932169 : Int) = (4032838245014585787547648 : Int) * 1 * 4066162883893814218932169 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2)) = N3.frac (4032838245014585787547648) (4066162883893814218932169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9113831954836599870290536994348192166472656808567515240845646441854287586471807276844686523297042991480352771980757574211834726492169600406239056916577553738253 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4066162883893814218932169 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (9039138646335868992858949083641627456993119308087981185362616279158063755283425766921226845468963240866451681475881162427532479405783337798924433803087473278976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4032838245014585787547648 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219 : Int) * 4066162883893814218932169 * (9039138646335868992858949083641627456993119308087981185362616279158063755283425766921226845468963240866451681475881162427532479405783337798924433803087473278976 : Int) = (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219 : Int) * 9113831954836599870290536994348192166472656808567515240845646441854287586471807276844686523297042991480352771980757574211834726492169600406239056916577553738253 * (4032838245014585787547648 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))) = N3.frac (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219) (9039138646335868992858949083641627456993119308087981185362616279158063755283425766921226845468963240866451681475881162427532479405783337798924433803087473278976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9039138646335868992858949083641627456993119308087981185362616279158063755283425766921226845468963240866451681475881162427532479405783337798924433803087473278976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219 : Int) * (4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488 : Int) = (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219 : Int) * 1 * 9039138646335868992858949083641627456993119308087981185362616279158063755283425766921226845468963240866451681475881162427532479405783337798924433803087473278976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2)))) = N3.frac (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219) (4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G010082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G010082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G010082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((458480627119 : Int) * 1099511627776 - (916961254237 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082F02LogUp - q11EdgeS005G010082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (916961254237 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (916961254237 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (916961254237 : Int) = (1 : Int) * 1099511627776 * (916961254237 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F02LogUp - q11EdgeS005G010082F02LogDown) / q11EdgeS005G010082F02LogDown) = N3.frac (1) (916961254237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (35510901824890913900517299971449250723901540138917068942495992525263821895756315512904819750056641303403917320083818852393877597665577398495774561369272216453120 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-156670770503300684882763343624812720165978863116047277556839714475356793875697338889730638658758728482228569630629147802035909642278199944 : Int) * 4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488 - (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219 : Int) * 862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245) * (35510901824890913900517299971449250723901540138917068942495992525263821895756315512904819750056641303403917320083818852393877597665577398495774561369272216453120 : Int) = (-6447223215936801867425613346374874780771623277326860474748044366644469497984381268634721234707056557781797497034394241834201059813115502835929881454301731063779 : Int) * 862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 * 4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) = N3.frac (-6447223215936801867425613346374874780771623277326860474748044366644469497984381268634721234707056557781797497034394241834201059813115502835929881454301731063779) (35510901824890913900517299971449250723901540138917068942495992525263821895756315512904819750056641303403917320083818852393877597665577398495774561369272216453120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35510901824890913900517299971449250723901540138917068942495992525263821895756315512904819750056641303403917320083818852393877597665577398495774561369272216453120 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3386583502282229795505266186852383682623056424991328138589476826216108502936965514460069632535614137974158985145933041800868758932645549630715805184294912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6447223215936801867425613346374874780771623277326860474748044366644469497984381268634721234707056557781797497034394241834201059813115502835929881454301731063779 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 35510901824890913900517299971449250723901540138917068942495992525263821895756315512904819750056641303403917320083818852393877597665577398495774561369272216453120) * (3386583502282229795505266186852383682623056424991328138589476826216108502936965514460069632535614137974158985145933041800868758932645549630715805184294912000000000000000000000 : Int) = (8774748106033307350511633459521284426142487063645675126342175148328864686359794116507262694774119557074195455559137916501358648991568879589605820486431480351974321990792723341 : Int) * 35510901824890913900517299971449250723901540138917068942495992525263821895756315512904819750056641303403917320083818852393877597665577398495774561369272216453120 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) + ((q11EdgeS005G010082F02LogK : Rat) * L2.lo)) = N3.frac (8774748106033307350511633459521284426142487063645675126342175148328864686359794116507262694774119557074195455559137916501358648991568879589605820486431480351974321990792723341) (3386583502282229795505266186852383682623056424991328138589476826216108502936965514460069632535614137974158985145933041800868758932645549630715805184294912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-156670770503300684882763343624812720165978863116047277556839714475356793875697338889730638658758728482228569630629147802035909642278199944 : Int) * 4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488 + (250020395222459453597844274781647118628549933226197090789634431232250791554675787043525169844351913116059343066313592252883291062587324182600095219 : Int) * 862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245) * (248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840 : Int) = (-45130562511530110828504822884728360595175381758238882830581428886524426698455121293372034306374608135789703768797993165102112923543991357834624564520026106972363 : Int) * 862932795070912398529362042316781081240074709340734990280055718441826011489310928233572274602713584675862400813573608949559518254745934245 * 4519569323167934496429474541820813728496559654043990592681308139579031877641712883460613422734481620433225840737940581213766239702891668899462216901543736639488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) = N3.frac (-45130562511530110828504822884728360595175381758238882830581428886524426698455121293372034306374608135789703768797993165102112923543991357834624564520026106972363) (248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (916961254237 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-45130562511530110828504822884728360595175381758238882830581428886524426698455121293372034306374608135789703768797993165102112923543991357834624564520026106972363 : Int) * 916961254237 + (1 : Int) * 248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840) * (248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840 : Int) = (-45130562511259023787884905078826497941552938397988906876206834143385265669571707219013637181595556544938340203885517314343505019117784195721918824863158160804043 : Int) * 248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840 * 916961254237 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) + ((q11EdgeS005G010082F02LogUp - q11EdgeS005G010082F02LogDown) / q11EdgeS005G010082F02LogDown)) = N3.frac (-45130562511259023787884905078826497941552938397988906876206834143385265669571707219013637181595556544938340203885517314343505019117784195721918824863158160804043) (248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (23706084515975608568536863307966685778361394974939296970126337783512759520558758601220487427749298965819112896021531292606081312528518847415010636290064384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-45130562511259023787884905078826497941552938397988906876206834143385265669571707219013637181595556544938340203885517314343505019117784195721918824863158160804043 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840) * (23706084515975608568536863307966685778361394974939296970126337783512759520558758601220487427749298965819112896021531292606081312528518847415010636290064384000000000000000000000 : Int) = (61423236742261627146815753292890920143407614232058774600682716839828665920469033502377239474765560093059519520658810647041722999123115951148524743615934032412425952303463227173 : Int) * 248576312774236397303621099800144755067310780972419482597471947676846753270294208590333738250396489123827421240586731966757143183659041789470421929584905515171840 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) + ((q11EdgeS005G010082F02LogUp - q11EdgeS005G010082F02LogDown) / q11EdgeS005G010082F02LogDown)) + ((q11EdgeS005G010082F02LogK : Rat) * L2.hi)) = N3.frac (61423236742261627146815753292890920143407614232058774600682716839828665920469033502377239474765560093059519520658810647041722999123115951148524743615934032412425952303463227173) (23706084515975608568536863307966685778361394974939296970126337783512759520558758601220487427749298965819112896021531292606081312528518847415010636290064384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3386583502282229795505266186852383682623056424991328138589476826216108502936965514460069632535614137974158985145933041800868758932645549630715805184294912000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2848870422621 : Int) * 3386583502282229795505266186852383682623056424991328138589476826216108502936965514460069632535614137974158985145933041800868758932645549630715805184294912000000000000000000000 ≤ (8774748106033307350511633459521284426142487063645675126342175148328864686359794116507262694774119557074195455559137916501358648991568879589605820486431480351974321990792723341 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (8774748106033307350511633459521284426142487063645675126342175148328864686359794116507262694774119557074195455559137916501358648991568879589605820486431480351974321990792723341 : Int) * 1099511627776 < ((2848870422621 : Int)+1) * 3386583502282229795505266186852383682623056424991328138589476826216108502936965514460069632535614137974158985145933041800868758932645549630715805184294912000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) + ((q11EdgeS005G010082F02LogK : Rat) * L2.lo))) = N3.frac (2848870422621) 1099511627776 := root129_rdn_cert (2848870422621 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23706084515975608568536863307966685778361394974939296970126337783512759520558758601220487427749298965819112896021531292606081312528518847415010636290064384000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2848870422623 : Int)-1) * 23706084515975608568536863307966685778361394974939296970126337783512759520558758601220487427749298965819112896021531292606081312528518847415010636290064384000000000000000000000 < (61423236742261627146815753292890920143407614232058774600682716839828665920469033502377239474765560093059519520658810647041722999123115951148524743615934032412425952303463227173 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (61423236742261627146815753292890920143407614232058774600682716839828665920469033502377239474765560093059519520658810647041722999123115951148524743615934032412425952303463227173 : Int) * 1099511627776 ≤ (2848870422623 : Int) * 23706084515975608568536863307966685778361394974939296970126337783512759520558758601220487427749298965819112896021531292606081312528518847415010636290064384000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) + ((q11EdgeS005G010082F02LogUp - q11EdgeS005G010082F02LogDown) / q11EdgeS005G010082F02LogDown)) + ((q11EdgeS005G010082F02LogK : Rat) * L2.hi))) = N3.frac (2848870422623) 1099511627776 := root129_rup_cert (2848870422623 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082F02LogPositive.lo = N3.frac (2848870422621) (1099511627776) := by simp only [q11EdgeS005G010082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082F02LogPositive.hi = N3.frac (2848870422623) (1099511627776) := by simp only [q11EdgeS005G010082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2848870422621 : Int) * 1099511627776 = (2848870422621 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) + ((q11EdgeS005G010082F02LogK : Rat) * L2.lo))) = q11EdgeS005G010082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2848870422623 : Int) * 1099511627776 = (2848870422623 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082F02LogY * q11EdgeS005G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F02LogY) * q11EdgeS005G010082F02LogP6) / ((1 : Rat) - (q11EdgeS005G010082F02LogY ^ 2))))) + ((q11EdgeS005G010082F02LogUp - q11EdgeS005G010082F02LogDown) / q11EdgeS005G010082F02LogDown)) + ((q11EdgeS005G010082F02LogK : Rat) * L2.hi))) = q11EdgeS005G010082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082F02LogValue : QI := ⟨((2848870422621 : Rat) / 1099511627776), ((2848870422623 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082F02LogValue_exact : logI q11EdgeS005G010082F02LogArgument = q11EdgeS005G010082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082F02LogArgument q11EdgeS005G010082F02LogK q11EdgeS005G010082F02LogPositive q11EdgeS005G010082F02LogValue q11EdgeS005G010082F02LogK_exact q11EdgeS005G010082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F02LogArgument = N3.frac (1732560773185397984556250914804120036337195961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (1732560773185397984556250914804120036337195961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F02LogPositive.lo = N3.frac (2848870422621) (1099511627776) := by simp only [q11EdgeS005G010082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082F02LogPositive.hi = N3.frac (2848870422623) (1099511627776) := by simp only [q11EdgeS005G010082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082F02LogValue.lo = N3.frac (2848870422621) (1099511627776) := by simp only [q11EdgeS005G010082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082F02LogValue.hi = N3.frac (2848870422623) (1099511627776) := by simp only [q11EdgeS005G010082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2848870422621 : Int) * 1099511627776 = (2848870422621 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F02LogPositive.lo = q11EdgeS005G010082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2848870422623 : Int) * 1099511627776 = (2848870422623 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082F02LogPositive.hi = q11EdgeS005G010082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082F02AtanMagnitude : Rat := ((39558621950165410453781 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082F02AtanReduced : Rat := ((12948984616150000000000 : Rat) / 39558621950165410453781)
def q11EdgeS005G010082F02AtanRatio : Rat := ((12237316514434589546219 : Rat) / 171183472416811641815124)
def q11EdgeS005G010082F02AtanDown : Rat := ((78600297157 : Rat) / 1099511627776)
def q11EdgeS005G010082F02AtanUp : Rat := ((39300148579 : Rat) / 549755813888)
def q11EdgeS005G010082F02AtanIndex : Nat := 1
theorem q11EdgeS005G010082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082F02AtanArgument = q11EdgeS005G010082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082F02AtanArgument = N3.frac (39558621950165410453781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12948984616150000000000 ≤ (39558621950165410453781 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082F02AtanMagnitude = N3.frac (39558621950165410453781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (39558621950165410453781 : Int) * 12948984616150000000000 = (39558621950165410453781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082F02AtanArgument = q11EdgeS005G010082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082F02AtanMagnitude = q11EdgeS005G010082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G010082F02AtanMagnitude = N3.frac (39558621950165410453781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12948984616150000000000 < (39558621950165410453781 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12948984616150000000000 * (39558621950165410453781 : Int) = (12948984616150000000000 : Int) * 1 * (39558621950165410453781 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G010082F02AtanMagnitude) = N3.frac (12948984616150000000000) (39558621950165410453781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G010082F02AtanReduced = N3.frac (12948984616150000000000) (39558621950165410453781) := by simp only [q11EdgeS005G010082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12948984616150000000000 : Int) * 39558621950165410453781 = (12948984616150000000000 : Int) * 39558621950165410453781 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G010082F02AtanMagnitude) = q11EdgeS005G010082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G010082F02AtanIndex_exact : atIdx q11EdgeS005G010082F02AtanReduced = q11EdgeS005G010082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G010082F02AtanReduced = N3.frac (12948984616150000000000) (39558621950165410453781) := by simp only [q11EdgeS005G010082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (39558621950165410453781 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 39558621950165410453781 ≤ (12948984616150000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (39558621950165410453781 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (12948984616150000000000 : Int) * 8 < (3 : Int) * 39558621950165410453781 := by decide +kernel
  have hBridge25 : q11EdgeS005G010082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G010082F02AtanIndex]
theorem q11EdgeS005G010082F02AtanRatio_exact : (q11EdgeS005G010082F02AtanReduced - (q11EdgeS005G010082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082F02AtanReduced * ((q11EdgeS005G010082F02AtanIndex : Rat) / 4)) = q11EdgeS005G010082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G010082F02AtanReduced = N3.frac (12948984616150000000000) (39558621950165410453781) := by simp only [q11EdgeS005G010082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G010082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G010082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (158234487800661641815124 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12948984616150000000000 : Int) * 4 - (1 : Int) * 39558621950165410453781) * (158234487800661641815124 : Int) = (12237316514434589546219 : Int) * 39558621950165410453781 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082F02AtanReduced - ((q11EdgeS005G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12237316514434589546219) (158234487800661641815124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12948984616150000000000 : Int) * (1 : Int) * (39558621950165410453781 : Int) = (3237246154037500000000 : Int) * 39558621950165410453781 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F02AtanReduced * ((q11EdgeS005G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3237246154037500000000) (39558621950165410453781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 39558621950165410453781 + (3237246154037500000000 : Int) * 1) * (39558621950165410453781 : Int) = (42795868104202910453781 : Int) * 1 * 39558621950165410453781 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082F02AtanReduced * ((q11EdgeS005G010082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (42795868104202910453781) (39558621950165410453781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (158234487800661641815124 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39558621950165410453781 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (171183472416811641815124 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42795868104202910453781 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (12237316514434589546219 : Int) * 39558621950165410453781 * (171183472416811641815124 : Int) = (12237316514434589546219 : Int) * 158234487800661641815124 * (42795868104202910453781 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082F02AtanReduced - ((q11EdgeS005G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F02AtanReduced * ((q11EdgeS005G010082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12237316514434589546219) (171183472416811641815124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082F02AtanRatio = N3.frac (12237316514434589546219) (171183472416811641815124) := by simp only [q11EdgeS005G010082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (171183472416811641815124 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (171183472416811641815124 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (12237316514434589546219 : Int) * 171183472416811641815124 = (12237316514434589546219 : Int) * 171183472416811641815124 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082F02AtanReduced - ((q11EdgeS005G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F02AtanReduced * ((q11EdgeS005G010082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082F02AtanDown_exact : rdn q11EdgeS005G010082F02AtanRatio = q11EdgeS005G010082F02AtanDown := by
  have hBridge1 : q11EdgeS005G010082F02AtanRatio = N3.frac (12237316514434589546219) (171183472416811641815124) := by simp only [q11EdgeS005G010082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (171183472416811641815124 : Nat) := by decide +kernel
  have hInt3 : (78600297157 : Int) * 171183472416811641815124 ≤ (12237316514434589546219 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12237316514434589546219 : Int) * 1099511627776 < ((78600297157 : Int)+1) * 171183472416811641815124 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082F02AtanRatio) = N3.frac (78600297157) 1099511627776 := root129_rdn_cert (78600297157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (78600297157 : Int) * 1099511627776 = (78600297157 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082F02AtanRatio) = q11EdgeS005G010082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082F02AtanUp_exact : rup q11EdgeS005G010082F02AtanRatio = q11EdgeS005G010082F02AtanUp := by
  have hBridge1 : q11EdgeS005G010082F02AtanRatio = N3.frac (12237316514434589546219) (171183472416811641815124) := by simp only [q11EdgeS005G010082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (171183472416811641815124 : Nat) := by decide +kernel
  have hInt3 : ((78600297158 : Int)-1) * 171183472416811641815124 < (12237316514434589546219 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12237316514434589546219 : Int) * 1099511627776 ≤ (78600297158 : Int) * 171183472416811641815124 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082F02AtanRatio) = N3.frac (78600297158) 1099511627776 := root129_rup_cert (78600297158 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F02AtanUp = N3.frac (39300148579) (549755813888) := by simp only [q11EdgeS005G010082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (78600297158 : Int) * 549755813888 = (39300148579 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082F02AtanRatio) = q11EdgeS005G010082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082F02AtanH0 : Rat := ((8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G010082F02AtanH1 : Rat := ((2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G010082F02AtanH2 : Rat := ((1219973268655050468885618048948087944586166260399617381883528486202392943213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G010082F02AtanH3 : Rat := ((144115972774220844319149191544726125580180767161039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G010082F02AtanH4 : Rat := ((13242581955342402601224095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G010082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F02AtanP1 : Rat := ((6178006713168702282649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G010082F02AtanP2 : Rat := ((38167766947957552038436351305644983086457201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G010082F02AtanP3 : Rat := ((235800720431140267540242107406743435752865227291090640127143405449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G010082F02AtanP4 : Rat := ((1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G010082F02AtanP5 : Rat := ((8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G010082F02AtanP6 : Rat := ((55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G010082F02AtanH6_exact : hsum (-q11EdgeS005G010082F02AtanDown ^ 2) 6 0 = q11EdgeS005G010082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge8 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (-6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082F02AtanH5_exact : hsum (-q11EdgeS005G010082F02AtanDown ^ 2) 5 1 = q11EdgeS005G010082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge8 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (-6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6178006713168702282649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH6)) = q11EdgeS005G010082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F02AtanDown ^ 2) 5 0 q11EdgeS005G010082F02AtanH6 q11EdgeS005G010082F02AtanH5 q11EdgeS005G010082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bbfe92aa4b4acd62 : q11EdgeS005G010082F02AtanH4 = N3.frac (13242581955342402601224095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanH4_exact : hsum (-q11EdgeS005G010082F02AtanDown ^ 2) 4 2 = q11EdgeS005G010082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge8 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (-6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F02AtanH4 = N3.frac (13242581955342402601224095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbfe92aa4b4acd62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6178006713168702282649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6178006713168702282649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH5) = N3.frac (-6178006713168702282649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6178006713168702282649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242581955342402601224095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH5)) = N3.frac (13242581955342402601224095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242581955342402601224095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242581955342402601224095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH5)) = q11EdgeS005G010082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F02AtanDown ^ 2) 4 1 q11EdgeS005G010082F02AtanH5 q11EdgeS005G010082F02AtanH4 q11EdgeS005G010082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e31b8eaa7b454c08 : q11EdgeS005G010082F02AtanH3 = N3.frac (144115972774220844319149191544726125580180767161039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanH3_exact : hsum (-q11EdgeS005G010082F02AtanDown ^ 2) 3 3 = q11EdgeS005G010082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge8 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (-6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F02AtanH3 = N3.frac (144115972774220844319149191544726125580180767161039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e31b8eaa7b454c08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F02AtanH4 = N3.frac (13242581955342402601224095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbfe92aa4b4acd62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6178006713168702282649 : Int) * (13242581955342402601224095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-81812760219792083287943842026556195108079227655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH4) = N3.frac (-81812760219792083287943842026556195108079227655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-81812760219792083287943842026556195108079227655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144115972774220844319149191544726125580180767161039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH4)) = N3.frac (144115972774220844319149191544726125580180767161039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144115972774220844319149191544726125580180767161039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144115972774220844319149191544726125580180767161039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH4)) = q11EdgeS005G010082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F02AtanDown ^ 2) 3 2 q11EdgeS005G010082F02AtanH4 q11EdgeS005G010082F02AtanH3 q11EdgeS005G010082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f39bcd61bfae8c37 : q11EdgeS005G010082F02AtanH2 = N3.frac (1219973268655050468885618048948087944586166260399617381883528486202392943213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanH2_exact : hsum (-q11EdgeS005G010082F02AtanDown ^ 2) 2 4 = q11EdgeS005G010082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge8 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (-6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F02AtanH2 = N3.frac (1219973268655050468885618048948087944586166260399617381883528486202392943213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f39bcd61bfae8c37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F02AtanH3 = N3.frac (144115972774220844319149191544726125580180767161039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e31b8eaa7b454c08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6178006713168702282649 : Int) * (144115972774220844319149191544726125580180767161039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-890349447273974303121423813350917376456016027037311218948922258678512311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH3) = N3.frac (-890349447273974303121423813350917376456016027037311218948922258678512311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-890349447273974303121423813350917376456016027037311218948922258678512311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219973268655050468885618048948087944586166260399617381883528486202392943213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH3)) = N3.frac (1219973268655050468885618048948087944586166260399617381883528486202392943213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219973268655050468885618048948087944586166260399617381883528486202392943213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219973268655050468885618048948087944586166260399617381883528486202392943213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH3)) = q11EdgeS005G010082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F02AtanDown ^ 2) 2 3 q11EdgeS005G010082F02AtanH3 q11EdgeS005G010082F02AtanH2 q11EdgeS005G010082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5bfaf8f61ad3d543 : q11EdgeS005G010082F02AtanH1 = N3.frac (2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanH1_exact : hsum (-q11EdgeS005G010082F02AtanDown ^ 2) 1 5 = q11EdgeS005G010082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge8 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (-6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F02AtanH1 = N3.frac (2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bfaf8f61ad3d543
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F02AtanH2 = N3.frac (1219973268655050468885618048948087944586166260399617381883528486202392943213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f39bcd61bfae8c37
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6178006713168702282649 : Int) * (1219973268655050468885618048948087944586166260399617381883528486202392943213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7537003043637266553322014671838551426312403413238627117705167159135079874510500979795082532211237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH2) = N3.frac (-7537003043637266553322014671838551426312403413238627117705167159135079874510500979795082532211237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7537003043637266553322014671838551426312403413238627117705167159135079874510500979795082532211237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH2)) = N3.frac (2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH2)) = q11EdgeS005G010082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F02AtanDown ^ 2) 1 4 q11EdgeS005G010082F02AtanH2 q11EdgeS005G010082F02AtanH1 q11EdgeS005G010082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_89acef3b8ac20e87 : q11EdgeS005G010082F02AtanH0 = N3.frac (8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanH0_exact : hsum (-q11EdgeS005G010082F02AtanDown ^ 2) 0 6 = q11EdgeS005G010082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge8 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (-6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F02AtanH0 = N3.frac (8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89acef3b8ac20e87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F02AtanH1 = N3.frac (2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bfaf8f61ad3d543
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6178006713168702282649 : Int) * (2459528023445013878612928055953994140939811319908695322171127889875528703402129334296726127879534043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15194980640069845120243193688329301386849875270254628239232892317546278797667449354529053662825238273826907130144603719907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH1) = N3.frac (-15194980640069845120243193688329301386849875270254628239232892317546278797667449354529053662825238273826907130144603719907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15194980640069845120243193688329301386849875270254628239232892317546278797667449354529053662825238273826907130144603719907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH1)) = N3.frac (8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F02AtanDown ^ 2)) * q11EdgeS005G010082F02AtanH1)) = q11EdgeS005G010082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F02AtanDown ^ 2) 0 5 q11EdgeS005G010082F02AtanH1 q11EdgeS005G010082F02AtanH0 q11EdgeS005G010082F02AtanH1_exact hBridge33
theorem q11EdgeS005G010082F02AtanP0_exact : (q11EdgeS005G010082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G010082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51f49e5b8ea48dc1 : q11EdgeS005G010082F02AtanP1 = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanP1_exact : (q11EdgeS005G010082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G010082F02AtanP1 = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51f49e5b8ea48dc1
  have hBridge2 : q11EdgeS005G010082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge10 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6178006713168702282649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F02AtanP0 * (q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6178006713168702282649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6178006713168702282649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F02AtanP0 * (q11EdgeS005G010082F02AtanDown ^ 2)) = q11EdgeS005G010082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02AtanDown ^ 2) 0 q11EdgeS005G010082F02AtanP0 q11EdgeS005G010082F02AtanP1 q11EdgeS005G010082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad87aaafa609b995 : q11EdgeS005G010082F02AtanP2 = N3.frac (38167766947957552038436351305644983086457201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanP2_exact : (q11EdgeS005G010082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G010082F02AtanP2 = N3.frac (38167766947957552038436351305644983086457201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad87aaafa609b995
  have hBridge2 : q11EdgeS005G010082F02AtanP1 = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51f49e5b8ea48dc1
  have hBridge3 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge10 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6178006713168702282649 : Int) * (6178006713168702282649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38167766947957552038436351305644983086457201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F02AtanP1 * (q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (38167766947957552038436351305644983086457201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38167766947957552038436351305644983086457201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38167766947957552038436351305644983086457201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F02AtanP1 * (q11EdgeS005G010082F02AtanDown ^ 2)) = q11EdgeS005G010082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02AtanDown ^ 2) 1 q11EdgeS005G010082F02AtanP1 q11EdgeS005G010082F02AtanP2 q11EdgeS005G010082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b5b178c0f89e561e : q11EdgeS005G010082F02AtanP3 = N3.frac (235800720431140267540242107406743435752865227291090640127143405449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanP3_exact : (q11EdgeS005G010082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G010082F02AtanP3 = N3.frac (235800720431140267540242107406743435752865227291090640127143405449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5b178c0f89e561e
  have hBridge2 : q11EdgeS005G010082F02AtanP2 = N3.frac (38167766947957552038436351305644983086457201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad87aaafa609b995
  have hBridge3 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge10 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38167766947957552038436351305644983086457201 : Int) * (6178006713168702282649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (235800720431140267540242107406743435752865227291090640127143405449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F02AtanP2 * (q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (235800720431140267540242107406743435752865227291090640127143405449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235800720431140267540242107406743435752865227291090640127143405449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (235800720431140267540242107406743435752865227291090640127143405449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F02AtanP2 * (q11EdgeS005G010082F02AtanDown ^ 2)) = q11EdgeS005G010082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02AtanDown ^ 2) 2 q11EdgeS005G010082F02AtanP2 q11EdgeS005G010082F02AtanP3 q11EdgeS005G010082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc2092b66d30508a : q11EdgeS005G010082F02AtanP4 = N3.frac (1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanP4_exact : (q11EdgeS005G010082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G010082F02AtanP4 = N3.frac (1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc2092b66d30508a
  have hBridge2 : q11EdgeS005G010082F02AtanP3 = N3.frac (235800720431140267540242107406743435752865227291090640127143405449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5b178c0f89e561e
  have hBridge3 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge10 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235800720431140267540242107406743435752865227291090640127143405449 : Int) * (6178006713168702282649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F02AtanP3 * (q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F02AtanP3 * (q11EdgeS005G010082F02AtanDown ^ 2)) = q11EdgeS005G010082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02AtanDown ^ 2) 3 q11EdgeS005G010082F02AtanP3 q11EdgeS005G010082F02AtanP4 q11EdgeS005G010082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7074ba52ab74dc35 : q11EdgeS005G010082F02AtanP5 = N3.frac (8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanP5_exact : (q11EdgeS005G010082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G010082F02AtanP5 = N3.frac (8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7074ba52ab74dc35
  have hBridge2 : q11EdgeS005G010082F02AtanP4 = N3.frac (1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc2092b66d30508a
  have hBridge3 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge10 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1456778433793600946895243791760067371535509430695634021483024334147810467220013604754401 : Int) * (6178006713168702282649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F02AtanP4 * (q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F02AtanP4 * (q11EdgeS005G010082F02AtanDown ^ 2)) = q11EdgeS005G010082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02AtanDown ^ 2) 4 q11EdgeS005G010082F02AtanP4 q11EdgeS005G010082F02AtanP5 q11EdgeS005G010082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5ddad09999e5e2f : q11EdgeS005G010082F02AtanP6 = N3.frac (55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanP6_exact : (q11EdgeS005G010082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G010082F02AtanP6 = N3.frac (55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a5ddad09999e5e2f
  have hBridge2 : q11EdgeS005G010082F02AtanP5 = N3.frac (8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7074ba52ab74dc35
  have hBridge3 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78600297157 : Int) * (78600297157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6178006713168702282649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F02AtanDown ^ 2) = (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanDown) := pow_two q11EdgeS005G010082F02AtanDown
  have hBridge10 : (q11EdgeS005G010082F02AtanDown ^ 2) = N3.frac (6178006713168702282649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8999986943576254553456788253535905763829911763616501253630730479290017910111659442109449578712815327728688249 : Int) * (6178006713168702282649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F02AtanP5 * (q11EdgeS005G010082F02AtanDown ^ 2)) = N3.frac (55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F02AtanP5 * (q11EdgeS005G010082F02AtanDown ^ 2)) = q11EdgeS005G010082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F02AtanDown ^ 2) 5 q11EdgeS005G010082F02AtanP5 q11EdgeS005G010082F02AtanP6 q11EdgeS005G010082F02AtanP5_exact hBridge19
def q11EdgeS005G010082F02AtanSeries : QI := ⟨((11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523 : Rat) / (45045 * 2 ^ 520)), ((11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G010082F02AtanShifted : QI := ⟨((4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G010082F02AtanPositive : QI := ⟨((18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G010082F02AtanValue : QI := ⟨((1379285122395 : Rat) / 1099511627776), ((1379285122397 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f56673ba316e6676 : q11EdgeS005G010082F02AtanSeries.lo = N3.frac (11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3660489ab6f98647 : q11EdgeS005G010082F02AtanSeries.hi = N3.frac (11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanSeries_exact : atser q11EdgeS005G010082F02AtanRatio = q11EdgeS005G010082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082F02AtanRatio q11EdgeS005G010082F02AtanDown q11EdgeS005G010082F02AtanUp q11EdgeS005G010082F02AtanH0 q11EdgeS005G010082F02AtanP6 q11EdgeS005G010082F02AtanSeries
    q11EdgeS005G010082F02AtanDown_exact q11EdgeS005G010082F02AtanUp_exact q11EdgeS005G010082F02AtanH0_exact q11EdgeS005G010082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F02AtanDown = N3.frac (78600297157) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F02AtanUp = N3.frac (39300148579) (549755813888) := by simp only [q11EdgeS005G010082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F02AtanH0 = N3.frac (8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89acef3b8ac20e87
  have hBridge7 : q11EdgeS005G010082F02AtanP6 = N3.frac (55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a5ddad09999e5e2f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78600297157 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (78600297157 : Int) * (8932300846931068418037516737302106843165580696883004843719001778095797731490687290037192095452852347651577583755425460827933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (702081500864504749153246714326306704354977837329467324379383884765741075308134517575086344284485703008659069183016497232039197046086481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanH0) = N3.frac (702081500864504749153246714326306704354977837329467324379383884765741075308134517575086344284485703008659069183016497232039197046086481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78600297157 : Int) * (55601979755844771199845366096326412167432344913660275917609929593077912453349586455237943824375973009458954390023240269168802891601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4370332131326897323872521207620709082427842747907015195670751315229772009086508395384764663737624498634485386850336361292676572673799459478357 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanP6) = N3.frac (4370332131326897323872521207620709082427842747907015195670751315229772009086508395384764663737624498634485386850336361292676572673799459478357) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4370332131326897323872521207620709082427842747907015195670751315229772009086508395384764663737624498634485386850336361292676572673799459478357 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4370332131326897323872521207620709082427842747907015195670751315229772009086508395384764663737624498634485386850336361292676572673799459478357 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanP6) / (13 : Rat)) = N3.frac (4370332131326897323872521207620709082427842747907015195670751315229772009086508395384764663737624498634485386850336361292676572673799459478357) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((702081500864504749153246714326306704354977837329467324379383884765741075308134517575086344284485703008659069183016497232039197046086481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4370332131326897323872521207620709082427842747907015195670751315229772009086508395384764663737624498634485386850336361292676572673799459478357 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanH0) - ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanP6) / (13 : Rat))) = N3.frac (11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((702081500864504749153246714326306704354977837329467324379383884765741075308134517575086344284485703008659069183016497232039197046086481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4370332131326897323872521207620709082427842747907015195670751315229772009086508395384764663737624498634485386850336361292676572673799459478357 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11033937900295590152780764771830275505158161341879776890552300839747821043852448251138168757622675075797145089733025592495988735392380263915207036631707282993533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanH0) + ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanP6) / (13 : Rat))) = N3.frac (11033937900295590152780764771830275505158161341879776890552300839747821043852448251138168757622675075797145089733025592495988735392380263915207036631707282993533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((39300148579 : Int) * 1099511627776 - (78600297157 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082F02AtanUp - q11EdgeS005G010082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11033937900295590152780764771830275505158161341879776890552300839747821043852448251138168757622675075797145089733025592495988735392380263915207036631707282993533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanH0) + ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F02AtanUp - q11EdgeS005G010082F02AtanDown)) = N3.frac (11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082F02AtanSeries.lo = N3.frac (11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f56673ba316e6676
  have hBridge52 : q11EdgeS005G010082F02AtanSeries.hi = N3.frac (11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3660489ab6f98647
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanH0) - ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanP6) / (13 : Rat))) = q11EdgeS005G010082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanH0) + ((q11EdgeS005G010082F02AtanDown * q11EdgeS005G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F02AtanUp - q11EdgeS005G010082F02AtanDown)) = q11EdgeS005G010082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1a9b60ac40dc548 : q11EdgeS005G010082F02AtanShifted.lo = N3.frac (4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1651b99821384191 : q11EdgeS005G010082F02AtanShifted.hi = N3.frac (4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanShifted_exact : atanS q11EdgeS005G010082F02AtanReduced = q11EdgeS005G010082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082F02AtanReduced q11EdgeS005G010082F02AtanRatio q11EdgeS005G010082F02AtanIndex q11EdgeS005G010082F02AtanSeries q11EdgeS005G010082F02AtanShifted
    q11EdgeS005G010082F02AtanIndex_exact q11EdgeS005G010082F02AtanRatio_exact q11EdgeS005G010082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F02AtanSeries.lo = N3.frac (11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f56673ba316e6676
  have hBridge9 : q11EdgeS005G010082F02AtanSeries.hi = N3.frac (11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3660489ab6f98647
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11033937900295559866379094676431821068586192530365835665602057844132515045545833708818145788119495059378025387995250055512257862561396505666558407201453097979523 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G010082F02AtanSeries.lo) = N3.frac (4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11033937900436209316229748641892859552374194518122222493888644465238271769098773121113305099980994264209640085573919996608352496720705717979680577443329123971453 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G010082F02AtanSeries.hi) = N3.frac (4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082F02AtanShifted.lo = N3.frac (4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1a9b60ac40dc548
  have hBridge21 : q11EdgeS005G010082F02AtanShifted.hi = N3.frac (4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1651b99821384191
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G010082F02AtanSeries.lo) = q11EdgeS005G010082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G010082F02AtanSeries.hi) = q11EdgeS005G010082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f7542c392c774184 : q11EdgeS005G010082F02AtanPositive.lo = N3.frac (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7cc4645fd5c16c4 : q11EdgeS005G010082F02AtanPositive.hi = N3.frac (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F02AtanPositive_exact : atanP q11EdgeS005G010082F02AtanMagnitude = q11EdgeS005G010082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082F02AtanMagnitude q11EdgeS005G010082F02AtanReduced q11EdgeS005G010082F02AtanShifted q11EdgeS005G010082F02AtanPositive
    q11EdgeS005G010082F02AtanReduced_exact q11EdgeS005G010082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F02AtanMagnitude = N3.frac (39558621950165410453781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12948984616150000000000 < (39558621950165410453781 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G010082F02AtanShifted.lo = N3.frac (4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1a9b60ac40dc548
  have hBridge24 : q11EdgeS005G010082F02AtanShifted.hi = N3.frac (4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1651b99821384191
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4664485764859251504541259652460952165075649089037164011602768091296368933576276591887527415462212198138735671382502940557152580161082165295609858559443888440291417961932535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F02AtanShifted.hi) = N3.frac (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4664485764845838127717845920307858655554225586186535331778083153418646010705725194677008377780857043939185481735566031689788941616433187294644327192015751403732561273969690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F02AtanShifted.lo) = N3.frac (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G010082F02AtanPositive.lo = N3.frac (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7542c392c774184
  have hBridge46 : q11EdgeS005G010082F02AtanPositive.hi = N3.frac (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7cc4645fd5c16c4
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F02AtanShifted.hi) = q11EdgeS005G010082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F02AtanShifted.lo) = q11EdgeS005G010082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G010082F02AtanValue_exact : atanI q11EdgeS005G010082F02AtanArgument = q11EdgeS005G010082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082F02AtanArgument q11EdgeS005G010082F02AtanMagnitude q11EdgeS005G010082F02AtanPositive q11EdgeS005G010082F02AtanValue
    q11EdgeS005G010082F02AtanMagnitude_exact q11EdgeS005G010082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F02AtanArgument = N3.frac (39558621950165410453781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12948984616150000000000 ≤ (39558621950165410453781 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F02AtanPositive.lo = N3.frac (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7542c392c774184
  have hBridge10 : q11EdgeS005G010082F02AtanPositive.hi = N3.frac (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7cc4645fd5c16c4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1379285122395 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8091617148040153042376274668582709677697792051425354044683975040812563898014283248833504764142899065227801029718328699816093319853752544247770936185275612872957197164899991552 rfl
  have hInt13 : (18496887213601245425431708975404446291853783724894762546285014235376248220608425060721078532237675153347941154615350153853076635298649930111493913419171055703193501770213476627 : Int) * 1099511627776 < ((1379285122395 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6653370845228018011098138320777210703462072044975631299543510926776470787890573283638185366739136210658368038934265640044925812257188208760947416341068579127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G010082F02AtanPositive.lo) = N3.frac (1379285122395) 1099511627776 := root129_rdn_cert (1379285122395 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1379285122397 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8094793020917915487740287992543982491982465027127837730304992742141408401038449115764569480184250217274640826321772025690947132449204222496646975225508186013317128443444330495 rfl
  have hInt17 : (18496887213614658802328847647523880656642579292692190828015498493735976070200113887769542743348554590209849794916697239099871119186561879811764540447153896504795950220808042221 : Int) * 1099511627776 ≤ (1379285122397 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6650194972350255565734124996815937889177399069273147613922493225447626284866407416707120650697785058611528242330822314170071999661736530512071377300836005986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G010082F02AtanPositive.hi) = N3.frac (1379285122397) 1099511627776 := root129_rup_cert (1379285122397 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082F02AtanValue.lo = N3.frac (1379285122395) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082F02AtanValue.hi = N3.frac (1379285122397) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1379285122395 : Int) * 1099511627776 = (1379285122395 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082F02AtanPositive.lo) = q11EdgeS005G010082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1379285122397 : Int) * 1099511627776 = (1379285122397 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082F02AtanPositive.hi) = q11EdgeS005G010082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082F02 : EV := ⟨⟨((2695416535689 : Rat) / 1099511627776), ((2695416535695 : Rat) / 1099511627776)⟩, ⟨((2848870422621 : Rat) / 2199023255552), ((2848870422623 : Rat) / 2199023255552)⟩, ⟨((1379285122395 : Rat) / 1099511627776), ((1379285122397 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G010082F02AtU_exact : edge q11EdgeS005G010082F02U q11EdgeS005G010082Y = q11EdgeS005G010082F02 := by
  refine q11Edge082_exact q11EdgeS005G010082F02U q11EdgeS005G010082Y q11EdgeS005G010082F02LogArgument q11EdgeS005G010082F02AtanArgument q11EdgeS005G010082F02LogValue q11EdgeS005G010082F02AtanValue q11EdgeS005G010082F02
    q11EdgeS005G010082F02LogArgument_exact q11EdgeS005G010082F02AtanArgument_exact q11EdgeS005G010082F02LogValue_exact q11EdgeS005G010082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F02U = N3.frac (39558621950165410453781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (39558621950165410453781 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082F02LogValue.lo = N3.frac (2848870422621) (1099511627776) := by simp only [q11EdgeS005G010082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082F02LogValue.hi = N3.frac (2848870422623) (1099511627776) := by simp only [q11EdgeS005G010082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2848870422621 : Int) * (2199023255552 : Int) = (2848870422621 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.lo) = N3.frac (2848870422621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2848870422623 : Int) * (2199023255552 : Int) = (2848870422623 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.hi) = N3.frac (2848870422623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082F02AtanValue.lo = N3.frac (1379285122395) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082F02AtanValue.hi = N3.frac (1379285122397) (1099511627776) := by simp only [q11EdgeS005G010082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2848870422621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (649847167069 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.lo) - (1 : Rat)) = N3.frac (649847167069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39558621950165410453781 : Int) * (649847167069 : Int) * (25057543344234544216944347709440000 : Int) = (25707058407468552079343180609737889 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.lo) - (1 : Rat))) = N3.frac (25707058407468552079343180609737889) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (1379285122395 : Int) * (19576205737683237669487771648 : Int) = (27906784111214726318248828125 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082F02AtanValue.lo) = N3.frac (27906784111214726318248828125) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((25707058407468552079343180609737889 : Int) * 19576205737683237669487771648 + (27906784111214726318248828125 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (61427742069823401766701680609737889 : Int) * 25057543344234544216944347709440000 * 19576205737683237669487771648 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F02AtanValue.lo)) = N3.frac (61427742069823401766701680609737889) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2848870422623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (649847167071 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.hi) - (1 : Rat)) = N3.frac (649847167071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (39558621950165410453781 : Int) * (649847167071 : Int) * (25057543344234544216944347709440000 : Int) = (25707058407547669323243511430645451 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.hi) - (1 : Rat))) = N3.frac (25707058407547669323243511430645451) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40698972427615878730743808 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (1379285122397 : Int) * (40698972427615878730743808 : Int) = (58018262185561729511796875 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082F02AtanValue.hi) = N3.frac (58018262185561729511796875) (40698972427615878730743808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40698972427615878730743808 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((25707058407547669323243511430645451 : Int) * 40698972427615878730743808 + (58018262185561729511796875 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (61427742069954314949066611430645451 : Int) * 25057543344234544216944347709440000 * 40698972427615878730743808 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F02AtanValue.hi)) = N3.frac (61427742069954314949066611430645451) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt79 : (2695416535689 : Int) * 25057543344234544216944347709440000 ≤ (61427742069823401766701680609737889 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (61427742069823401766701680609737889 : Int) * 1099511627776 < ((2695416535689 : Int)+1) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F02AtanValue.lo))) = N3.frac (2695416535689) 1099511627776 := root129_rdn_cert (2695416535689 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt83 : ((2695416535695 : Int)-1) * 25057543344234544216944347709440000 < (61427742069954314949066611430645451 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (61427742069954314949066611430645451 : Int) * 1099511627776 ≤ (2695416535695 : Int) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F02AtanValue.hi))) = N3.frac (2695416535695) 1099511627776 := root129_rup_cert (2695416535695 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082F02.g.lo = N3.frac (2695416535689) (1099511627776) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2695416535689 : Int) * 1099511627776 = (2695416535689 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F02AtanValue.lo))) = q11EdgeS005G010082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082F02.g.hi = N3.frac (2695416535695) (1099511627776) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2695416535695 : Int) * 1099511627776 = (2695416535695 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F02AtanValue.hi))) = q11EdgeS005G010082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082F02.l.lo = N3.frac (2848870422621) (2199023255552) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2848870422621 : Int) * 2199023255552 = (2848870422621 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.lo) = q11EdgeS005G010082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082F02.l.hi = N3.frac (2848870422623) (2199023255552) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2848870422623 : Int) * 2199023255552 = (2848870422623 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F02LogValue.hi) = q11EdgeS005G010082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082F02.a.lo = N3.frac (1379285122395) (1099511627776) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1379285122395 : Int) * 1099511627776 = (1379285122395 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082F02AtanValue.lo = q11EdgeS005G010082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082F02.a.hi = N3.frac (1379285122397) (1099511627776) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1379285122397 : Int) * 1099511627776 = (1379285122397 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082F02AtanValue.hi = q11EdgeS005G010082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082F02_exact : edge (q11EdgeS005G010082X + frequencyEdge 2) q11EdgeS005G010082Y = q11EdgeS005G010082F02 := by
  rw [q11EdgeS005G010082F02U_exact]
  exact q11EdgeS005G010082F02AtU_exact

end Li2Lean.P0.Q11Data
end
