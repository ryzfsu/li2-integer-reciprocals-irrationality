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

def q11EdgeS005G010082F03U : Rat := ((50953473405678820298781 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082F03LogArgument : Rat := ((2763932654692508160947706971836647126110085961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082F03AtanArgument : Rat := ((50953473405678820298781 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082F03U_exact : q11EdgeS005G010082X + frequencyEdge 3 = q11EdgeS005G010082F03U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 2 + (7 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (50953473405678820298781 : Int) * 11394851455513409845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X + frequencyEdge 3) = N3.frac (50953473405678820298781) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082F03U = N3.frac (50953473405678820298781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (50953473405678820298781 : Int) * 11394851455513409845000 = (50953473405678820298781 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X + frequencyEdge 3) = q11EdgeS005G010082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082F03LogArgument_exact : q11EdgeS005G010082F03U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082F03LogArgument := by
  have hBridge1 : q11EdgeS005G010082F03U = N3.frac (50953473405678820298781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50953473405678820298781 : Int) * (50953473405678820298781 : Int) * (129842639693216074863882738618942924025000000 : Int) = (2596256452103218798106884471836647126110085961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F03U * q11EdgeS005G010082F03U) = N3.frac (2596256452103218798106884471836647126110085961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03U ^ 2) = (q11EdgeS005G010082F03U * q11EdgeS005G010082F03U) := pow_two q11EdgeS005G010082F03U
  have hBridge8 : (q11EdgeS005G010082F03U ^ 2) = N3.frac (2596256452103218798106884471836647126110085961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2596256452103218798106884471836647126110085961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (2763932654692508160947706971836647126110085961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082F03U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (2763932654692508160947706971836647126110085961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082F03LogArgument = N3.frac (2763932654692508160947706971836647126110085961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2763932654692508160947706971836647126110085961 : Int) * 129842639693216074863882738618942924025000000 = (2763932654692508160947706971836647126110085961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082F03U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082F03AtanArgument_exact : q11EdgeS005G010082F03U / q11EdgeS005G010082Y = q11EdgeS005G010082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G010082F03U = N3.frac (50953473405678820298781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50953473405678820298781 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (50953473405678820298781 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F03U / q11EdgeS005G010082Y) = N3.frac (50953473405678820298781) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082F03AtanArgument = N3.frac (50953473405678820298781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50953473405678820298781 : Int) * 12948984616150000000000 = (50953473405678820298781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F03U / q11EdgeS005G010082Y) = q11EdgeS005G010082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082F03LogK : Int := 4
def q11EdgeS005G010082F03LogDown : Rat := ((731408442607 : Rat) / 549755813888)
def q11EdgeS005G010082F03LogUp : Rat := ((1462816885215 : Rat) / 1099511627776)
def q11EdgeS005G010082F03LogY : Rat := ((181652628719 : Rat) / 1281164256495)
theorem q11EdgeS005G010082F03LogK_exact : logRed q11EdgeS005G010082F03LogArgument = q11EdgeS005G010082F03LogK := by
  have hBridge1 : q11EdgeS005G010082F03LogArgument = N3.frac (2763932654692508160947706971836647126110085961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13567938634119301638237258634208456886259641 : Int) * 2763932654692508160947706971836647126110085961 + (-288817823916019192394680856929393663738249691 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082F03LogArgument.num = (2763932654692508160947706971836647126110085961 : Int) ∧ q11EdgeS005G010082F03LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (13567938634119301638237258634208456886259641) (-288817823916019192394680856929393663738249691) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2763932654692508160947706971836647126110085961 := by decide +kernel
  have hInt6 : (2763932654692508160947706971836647126110085961 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2763932654692508160947706971836647126110085961 = 150 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2763932654692508160947706971836647126110085961 : Int) * 1 * (2077482235091457197822123817903086784400000000 : Int) = (2763932654692508160947706971836647126110085961 : Int) * 129842639693216074863882738618942924025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F03LogArgument / pow2z (4 : Int)) = N3.frac (2763932654692508160947706971836647126110085961) (2077482235091457197822123817903086784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2763932654692508160947706971836647126110085961 : Int) * 3 ≤ (4 : Int) * 2077482235091457197822123817903086784400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2077482235091457197822123817903086784400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2077482235091457197822123817903086784400000000 ≤ (2763932654692508160947706971836647126110085961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 146 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2763932654692508160947706971836647126110085961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G010082F03LogDown_exact : rdn (q11EdgeS005G010082F03LogArgument / pow2z q11EdgeS005G010082F03LogK) = q11EdgeS005G010082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogArgument = N3.frac (2763932654692508160947706971836647126110085961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2077482235091457197822123817903086784400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2763932654692508160947706971836647126110085961 : Int) * 1 * (2077482235091457197822123817903086784400000000 : Int) = (2763932654692508160947706971836647126110085961 : Int) * 129842639693216074863882738618942924025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F03LogArgument / pow2z q11EdgeS005G010082F03LogK) = N3.frac (2763932654692508160947706971836647126110085961) (2077482235091457197822123817903086784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2077482235091457197822123817903086784400000000 : Nat) := by decide +kernel
  have hInt17 : (1462816885214 : Int) * 2077482235091457197822123817903086784400000000 ≤ (2763932654692508160947706971836647126110085961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2763932654692508160947706971836647126110085961 : Int) * 1099511627776 < ((1462816885214 : Int)+1) * 2077482235091457197822123817903086784400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082F03LogArgument / pow2z q11EdgeS005G010082F03LogK)) = N3.frac (1462816885214) 1099511627776 := root129_rdn_cert (1462816885214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F03LogDown = N3.frac (731408442607) (549755813888) := by simp only [q11EdgeS005G010082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1462816885214 : Int) * 549755813888 = (731408442607 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082F03LogArgument / pow2z q11EdgeS005G010082F03LogK)) = q11EdgeS005G010082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F03LogUp_exact : rup (q11EdgeS005G010082F03LogArgument / pow2z q11EdgeS005G010082F03LogK) = q11EdgeS005G010082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogArgument = N3.frac (2763932654692508160947706971836647126110085961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2077482235091457197822123817903086784400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2763932654692508160947706971836647126110085961 : Int) * 1 * (2077482235091457197822123817903086784400000000 : Int) = (2763932654692508160947706971836647126110085961 : Int) * 129842639693216074863882738618942924025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F03LogArgument / pow2z q11EdgeS005G010082F03LogK) = N3.frac (2763932654692508160947706971836647126110085961) (2077482235091457197822123817903086784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2077482235091457197822123817903086784400000000 : Nat) := by decide +kernel
  have hInt17 : ((1462816885215 : Int)-1) * 2077482235091457197822123817903086784400000000 < (2763932654692508160947706971836647126110085961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2763932654692508160947706971836647126110085961 : Int) * 1099511627776 ≤ (1462816885215 : Int) * 2077482235091457197822123817903086784400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082F03LogArgument / pow2z q11EdgeS005G010082F03LogK)) = N3.frac (1462816885215) 1099511627776 := root129_rup_cert (1462816885215 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F03LogUp = N3.frac (1462816885215) (1099511627776) := by simp only [q11EdgeS005G010082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1462816885215 : Int) * 1099511627776 = (1462816885215 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082F03LogArgument / pow2z q11EdgeS005G010082F03LogK)) = q11EdgeS005G010082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F03LogY_exact : logCoordinate q11EdgeS005G010082F03LogDown = q11EdgeS005G010082F03LogY := by
  have hBridge1 : q11EdgeS005G010082F03LogDown = N3.frac (731408442607) (549755813888) := by simp only [q11EdgeS005G010082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((731408442607 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (181652628719 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082F03LogDown - (1 : Rat)) = N3.frac (181652628719) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((731408442607 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1281164256495 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F03LogDown + (1 : Rat)) = N3.frac (1281164256495) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (181652628719 : Int) * 549755813888 * (1281164256495 : Int) = (181652628719 : Int) * 549755813888 * (1281164256495 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082F03LogDown - (1 : Rat)) / (q11EdgeS005G010082F03LogDown + (1 : Rat))) = N3.frac (181652628719) (1281164256495) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082F03LogDown = ((q11EdgeS005G010082F03LogDown - (1 : Rat)) / (q11EdgeS005G010082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082F03LogDown = N3.frac (181652628719) (1281164256495) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (181652628719 : Int) * 1281164256495 = (181652628719 : Int) * 1281164256495 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082F03LogDown = q11EdgeS005G010082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082F03LogH0 : Rat := ((923580650494603973476175178653043658428386899899856316059141061066865859242864623000548203542018300294718478501490667899932 : Rat) / 917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125)
def q11EdgeS005G010082F03LogH1 : Rat := ((188577844835560113099424235751208882237418696295545004456656791427585570172085751951698555874126287 : Rat) / 558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125)
def q11EdgeS005G010082F03LogH2 : Rat := ((69093834663883110883284169478280280823129190312373243477471480760921658592 : Rat) / 340501953009897908152351554763624971149003144120244227399498133510148078125)
def q11EdgeS005G010082F03LogH3 : Rat := ((30106484351380729191263073113566672538528295129847 : Rat) / 207448347604201487373189902407381063857816612298125)
def q11EdgeS005G010082F03LogH4 : Rat := ((2039131052334328157640436 : Rat) / 18055200373324247646535275)
def q11EdgeS005G010082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F03LogP1 : Rat := ((32997677520522863580961 : Rat) / 1641381852120386149685025)
def q11EdgeS005G010082F03LogP2 : Rat := ((1088846721748419918063280365717735360201683521 : Rat) / 2694134384470149186664803927368585244906709250625)
def q11EdgeS005G010082F03LogP3 : Rat := ((35929412993532849321847972858603599740457891798438533368970883043681 : Rat) / 4422103285842829976004565646280843781155884988574600355837638097534390625)
def q11EdgeS005G010082F03LogP4 : Rat := ((1185587183462280988988715367184721213249673424582228507146624616930570719142681362642957441 : Rat) / 7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625)
def q11EdgeS005G010082F03LogP5 : Rat := ((39121623552353325518562854921605653192821248232404601768316194628616766147317043547130879906369318098888780880801 : Rat) / 11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625)
def q11EdgeS005G010082F03LogP6 : Rat := ((1290922718059847144744715517993040901268344182933057044184084505389049171389267812001931405435862982094618563903977653979723282554029761 : Rat) / 19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625)
theorem q11EdgeS005G010082F03LogH6_exact : hsum (q11EdgeS005G010082F03LogY ^ 2) 6 0 = q11EdgeS005G010082F03LogH6 := by
  have hBridge1 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge8 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082F03LogH5_exact : hsum (q11EdgeS005G010082F03LogY ^ 2) 5 1 = q11EdgeS005G010082F03LogH5 := by
  have hBridge1 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge8 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32997677520522863580961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1641381852120386149685025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH6)) = q11EdgeS005G010082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 5 0 q11EdgeS005G010082F03LogH6 q11EdgeS005G010082F03LogH5 q11EdgeS005G010082F03LogH6_exact hBridge32
theorem q11EdgeS005G010082F03LogH4_exact : hsum (q11EdgeS005G010082F03LogY ^ 2) 4 2 = q11EdgeS005G010082F03LogH4 := by
  have hBridge1 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge8 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogH4 = N3.frac (2039131052334328157640436) (18055200373324247646535275) := by simp only [q11EdgeS005G010082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18055200373324247646535275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32997677520522863580961 : Int) * (1 : Int) * (18055200373324247646535275 : Int) = (32997677520522863580961 : Int) * 1641381852120386149685025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH5) = N3.frac (32997677520522863580961) (18055200373324247646535275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18055200373324247646535275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18055200373324247646535275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18055200373324247646535275 + (32997677520522863580961 : Int) * 9) * (18055200373324247646535275 : Int) = (2039131052334328157640436 : Int) * 9 * 18055200373324247646535275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH5)) = N3.frac (2039131052334328157640436) (18055200373324247646535275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18055200373324247646535275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18055200373324247646535275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2039131052334328157640436 : Int) * 18055200373324247646535275 = (2039131052334328157640436 : Int) * 18055200373324247646535275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH5)) = q11EdgeS005G010082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 4 1 q11EdgeS005G010082F03LogH5 q11EdgeS005G010082F03LogH4 q11EdgeS005G010082F03LogH5_exact hBridge32
theorem q11EdgeS005G010082F03LogH3_exact : hsum (q11EdgeS005G010082F03LogY ^ 2) 3 3 = q11EdgeS005G010082F03LogH3 := by
  have hBridge1 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge8 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogH3 = N3.frac (30106484351380729191263073113566672538528295129847) (207448347604201487373189902407381063857816612298125) := by simp only [q11EdgeS005G010082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F03LogH4 = N3.frac (2039131052334328157640436) (18055200373324247646535275) := by simp only [q11EdgeS005G010082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18055200373324247646535275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29635478229171641053312843201054437693973801756875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32997677520522863580961 : Int) * (2039131052334328157640436 : Int) * (29635478229171641053312843201054437693973801756875 : Int) = (67286588887012591135747130358890692079213338996 : Int) * 1641381852120386149685025 * 18055200373324247646535275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH4) = N3.frac (67286588887012591135747130358890692079213338996) (29635478229171641053312843201054437693973801756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29635478229171641053312843201054437693973801756875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (207448347604201487373189902407381063857816612298125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29635478229171641053312843201054437693973801756875 + (67286588887012591135747130358890692079213338996 : Int) * 7) * (207448347604201487373189902407381063857816612298125 : Int) = (30106484351380729191263073113566672538528295129847 : Int) * 7 * 29635478229171641053312843201054437693973801756875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH4)) = N3.frac (30106484351380729191263073113566672538528295129847) (207448347604201487373189902407381063857816612298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207448347604201487373189902407381063857816612298125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (207448347604201487373189902407381063857816612298125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30106484351380729191263073113566672538528295129847 : Int) * 207448347604201487373189902407381063857816612298125 = (30106484351380729191263073113566672538528295129847 : Int) * 207448347604201487373189902407381063857816612298125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH4)) = q11EdgeS005G010082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 3 2 q11EdgeS005G010082F03LogH4 q11EdgeS005G010082F03LogH3 q11EdgeS005G010082F03LogH4_exact hBridge32
theorem q11EdgeS005G010082F03LogH2_exact : hsum (q11EdgeS005G010082F03LogY ^ 2) 2 4 = q11EdgeS005G010082F03LogH2 := by
  have hBridge1 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge8 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogH2 = N3.frac (69093834663883110883284169478280280823129190312373243477471480760921658592) (340501953009897908152351554763624971149003144120244227399498133510148078125) := by simp only [q11EdgeS005G010082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F03LogH3 = N3.frac (30106484351380729191263073113566672538528295129847) (207448347604201487373189902407381063857816612298125) := by simp only [q11EdgeS005G010082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (207448347604201487373189902407381063857816612298125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (340501953009897908152351554763624971149003144120244227399498133510148078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32997677520522863580961 : Int) * (30106484351380729191263073113566672538528295129847 : Int) * (340501953009897908152351554763624971149003144120244227399498133510148078125 : Int) = (993444061903529252813858525555286593328561488324397997571854058892042967 : Int) * 1641381852120386149685025 * 207448347604201487373189902407381063857816612298125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH3) = N3.frac (993444061903529252813858525555286593328561488324397997571854058892042967) (340501953009897908152351554763624971149003144120244227399498133510148078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (340501953009897908152351554763624971149003144120244227399498133510148078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (340501953009897908152351554763624971149003144120244227399498133510148078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 340501953009897908152351554763624971149003144120244227399498133510148078125 + (993444061903529252813858525555286593328561488324397997571854058892042967 : Int) * 5) * (340501953009897908152351554763624971149003144120244227399498133510148078125 : Int) = (69093834663883110883284169478280280823129190312373243477471480760921658592 : Int) * 5 * 340501953009897908152351554763624971149003144120244227399498133510148078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH3)) = N3.frac (69093834663883110883284169478280280823129190312373243477471480760921658592) (340501953009897908152351554763624971149003144120244227399498133510148078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340501953009897908152351554763624971149003144120244227399498133510148078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (340501953009897908152351554763624971149003144120244227399498133510148078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69093834663883110883284169478280280823129190312373243477471480760921658592 : Int) * 340501953009897908152351554763624971149003144120244227399498133510148078125 = (69093834663883110883284169478280280823129190312373243477471480760921658592 : Int) * 340501953009897908152351554763624971149003144120244227399498133510148078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH3)) = q11EdgeS005G010082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 2 3 q11EdgeS005G010082F03LogH3 q11EdgeS005G010082F03LogH2 q11EdgeS005G010082F03LogH3_exact hBridge32
theorem q11EdgeS005G010082F03LogH1_exact : hsum (q11EdgeS005G010082F03LogY ^ 2) 1 5 = q11EdgeS005G010082F03LogH1 := by
  have hBridge1 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge8 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogH1 = N3.frac (188577844835560113099424235751208882237418696295545004456656791427585570172085751951698555874126287) (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125) := by simp only [q11EdgeS005G010082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F03LogH2 = N3.frac (69093834663883110883284169478280280823129190312373243477471480760921658592) (340501953009897908152351554763624971149003144120244227399498133510148078125) := by simp only [q11EdgeS005G010082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (340501953009897908152351554763624971149003144120244227399498133510148078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32997677520522863580961 : Int) * (69093834663883110883284169478280280823129190312373243477471480760921658592 : Int) * (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 : Int) = (2279936074895139133715698578135281943346233625969614379266303251416810182962759967362196593266912 : Int) * 1641381852120386149685025 * 340501953009897908152351554763624971149003144120244227399498133510148078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH2) = N3.frac (2279936074895139133715698578135281943346233625969614379266303251416810182962759967362196593266912) (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 + (2279936074895139133715698578135281943346233625969614379266303251416810182962759967362196593266912 : Int) * 3) * (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 : Int) = (188577844835560113099424235751208882237418696295545004456656791427585570172085751951698555874126287 : Int) * 3 * 558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH2)) = N3.frac (188577844835560113099424235751208882237418696295545004456656791427585570172085751951698555874126287) (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (188577844835560113099424235751208882237418696295545004456656791427585570172085751951698555874126287 : Int) * 558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 = (188577844835560113099424235751208882237418696295545004456656791427585570172085751951698555874126287 : Int) * 558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH2)) = q11EdgeS005G010082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 1 4 q11EdgeS005G010082F03LogH2 q11EdgeS005G010082F03LogH1 q11EdgeS005G010082F03LogH2_exact hBridge32
theorem q11EdgeS005G010082F03LogH0_exact : hsum (q11EdgeS005G010082F03LogY ^ 2) 0 6 = q11EdgeS005G010082F03LogH0 := by
  have hBridge1 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge8 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F03LogH0 = N3.frac (923580650494603973476175178653043658428386899899856316059141061066865859242864623000548203542018300294718478501490667899932) (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125) := by simp only [q11EdgeS005G010082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F03LogH1 = N3.frac (188577844835560113099424235751208882237418696295545004456656791427585570172085751951698555874126287) (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125) := by simp only [q11EdgeS005G010082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32997677520522863580961 : Int) * (188577844835560113099424235751208882237418696295545004456656791427585570172085751951698555874126287 : Int) * (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 : Int) = (6222630911399010527870157409918188766762185973630579555041904387066711350823804427227287268251952431811726251987962821807 : Int) * 1641381852120386149685025 * 558893726281994921897125611519220800882217388008726170232171464528506279967368975953009077842578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH1) = N3.frac (6222630911399010527870157409918188766762185973630579555041904387066711350823804427227287268251952431811726251987962821807) (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 + (6222630911399010527870157409918188766762185973630579555041904387066711350823804427227287268251952431811726251987962821807 : Int) * 1) * (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 : Int) = (923580650494603973476175178653043658428386899899856316059141061066865859242864623000548203542018300294718478501490667899932 : Int) * 1 * 917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH1)) = N3.frac (923580650494603973476175178653043658428386899899856316059141061066865859242864623000548203542018300294718478501490667899932) (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (923580650494603973476175178653043658428386899899856316059141061066865859242864623000548203542018300294718478501490667899932 : Int) * 917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 = (923580650494603973476175178653043658428386899899856316059141061066865859242864623000548203542018300294718478501490667899932 : Int) * 917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F03LogY ^ 2) * q11EdgeS005G010082F03LogH1)) = q11EdgeS005G010082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 0 5 q11EdgeS005G010082F03LogH1 q11EdgeS005G010082F03LogH0 q11EdgeS005G010082F03LogH1_exact hBridge32
theorem q11EdgeS005G010082F03LogP0_exact : (q11EdgeS005G010082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F03LogP0 := by
  have hBridge1 : q11EdgeS005G010082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082F03LogP1_exact : (q11EdgeS005G010082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F03LogP1 := by
  have hBridge1 : q11EdgeS005G010082F03LogP1 = N3.frac (32997677520522863580961) (1641381852120386149685025) := by simp only [q11EdgeS005G010082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge10 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (32997677520522863580961 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1 * 1641381852120386149685025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F03LogP0 * (q11EdgeS005G010082F03LogY ^ 2)) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32997677520522863580961 : Int) * 1641381852120386149685025 = (32997677520522863580961 : Int) * 1641381852120386149685025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F03LogP0 * (q11EdgeS005G010082F03LogY ^ 2)) = q11EdgeS005G010082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 0 q11EdgeS005G010082F03LogP0 q11EdgeS005G010082F03LogP1 q11EdgeS005G010082F03LogP0_exact hBridge19
theorem q11EdgeS005G010082F03LogP2_exact : (q11EdgeS005G010082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F03LogP2 := by
  have hBridge1 : q11EdgeS005G010082F03LogP2 = N3.frac (1088846721748419918063280365717735360201683521) (2694134384470149186664803927368585244906709250625) := by simp only [q11EdgeS005G010082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F03LogP1 = N3.frac (32997677520522863580961) (1641381852120386149685025) := by simp only [q11EdgeS005G010082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge10 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge9.trans hBridge8
  have hInt11 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2694134384470149186664803927368585244906709250625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32997677520522863580961 : Int) * (32997677520522863580961 : Int) * (2694134384470149186664803927368585244906709250625 : Int) = (1088846721748419918063280365717735360201683521 : Int) * 1641381852120386149685025 * 1641381852120386149685025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F03LogP1 * (q11EdgeS005G010082F03LogY ^ 2)) = N3.frac (1088846721748419918063280365717735360201683521) (2694134384470149186664803927368585244906709250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2694134384470149186664803927368585244906709250625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2694134384470149186664803927368585244906709250625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1088846721748419918063280365717735360201683521 : Int) * 2694134384470149186664803927368585244906709250625 = (1088846721748419918063280365717735360201683521 : Int) * 2694134384470149186664803927368585244906709250625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F03LogP1 * (q11EdgeS005G010082F03LogY ^ 2)) = q11EdgeS005G010082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 1 q11EdgeS005G010082F03LogP1 q11EdgeS005G010082F03LogP2 q11EdgeS005G010082F03LogP1_exact hBridge19
theorem q11EdgeS005G010082F03LogP3_exact : (q11EdgeS005G010082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F03LogP3 := by
  have hBridge1 : q11EdgeS005G010082F03LogP3 = N3.frac (35929412993532849321847972858603599740457891798438533368970883043681) (4422103285842829976004565646280843781155884988574600355837638097534390625) := by simp only [q11EdgeS005G010082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F03LogP2 = N3.frac (1088846721748419918063280365717735360201683521) (2694134384470149186664803927368585244906709250625) := by simp only [q11EdgeS005G010082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge10 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge9.trans hBridge8
  have hInt11 : (2694134384470149186664803927368585244906709250625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4422103285842829976004565646280843781155884988574600355837638097534390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1088846721748419918063280365717735360201683521 : Int) * (32997677520522863580961 : Int) * (4422103285842829976004565646280843781155884988574600355837638097534390625 : Int) = (35929412993532849321847972858603599740457891798438533368970883043681 : Int) * 2694134384470149186664803927368585244906709250625 * 1641381852120386149685025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F03LogP2 * (q11EdgeS005G010082F03LogY ^ 2)) = N3.frac (35929412993532849321847972858603599740457891798438533368970883043681) (4422103285842829976004565646280843781155884988574600355837638097534390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4422103285842829976004565646280843781155884988574600355837638097534390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4422103285842829976004565646280843781155884988574600355837638097534390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35929412993532849321847972858603599740457891798438533368970883043681 : Int) * 4422103285842829976004565646280843781155884988574600355837638097534390625 = (35929412993532849321847972858603599740457891798438533368970883043681 : Int) * 4422103285842829976004565646280843781155884988574600355837638097534390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F03LogP2 * (q11EdgeS005G010082F03LogY ^ 2)) = q11EdgeS005G010082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 2 q11EdgeS005G010082F03LogP2 q11EdgeS005G010082F03LogP3 q11EdgeS005G010082F03LogP2_exact hBridge19
theorem q11EdgeS005G010082F03LogP4_exact : (q11EdgeS005G010082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F03LogP4 := by
  have hBridge1 : q11EdgeS005G010082F03LogP4 = N3.frac (1185587183462280988988715367184721213249673424582228507146624616930570719142681362642957441) (7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625) := by simp only [q11EdgeS005G010082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F03LogP3 = N3.frac (35929412993532849321847972858603599740457891798438533368970883043681) (4422103285842829976004565646280843781155884988574600355837638097534390625) := by simp only [q11EdgeS005G010082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge10 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge9.trans hBridge8
  have hInt11 : (4422103285842829976004565646280843781155884988574600355837638097534390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35929412993532849321847972858603599740457891798438533368970883043681 : Int) * (32997677520522863580961 : Int) * (7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625 : Int) = (1185587183462280988988715367184721213249673424582228507146624616930570719142681362642957441 : Int) * 4422103285842829976004565646280843781155884988574600355837638097534390625 * 1641381852120386149685025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F03LogP3 * (q11EdgeS005G010082F03LogY ^ 2)) = N3.frac (1185587183462280988988715367184721213249673424582228507146624616930570719142681362642957441) (7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1185587183462280988988715367184721213249673424582228507146624616930570719142681362642957441 : Int) * 7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625 = (1185587183462280988988715367184721213249673424582228507146624616930570719142681362642957441 : Int) * 7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F03LogP3 * (q11EdgeS005G010082F03LogY ^ 2)) = q11EdgeS005G010082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 3 q11EdgeS005G010082F03LogP3 q11EdgeS005G010082F03LogP4 q11EdgeS005G010082F03LogP3_exact hBridge19
theorem q11EdgeS005G010082F03LogP5_exact : (q11EdgeS005G010082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F03LogP5 := by
  have hBridge1 : q11EdgeS005G010082F03LogP5 = N3.frac (39121623552353325518562854921605653192821248232404601768316194628616766147317043547130879906369318098888780880801) (11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625) := by simp only [q11EdgeS005G010082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F03LogP4 = N3.frac (1185587183462280988988715367184721213249673424582228507146624616930570719142681362642957441) (7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625) := by simp only [q11EdgeS005G010082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge10 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge9.trans hBridge8
  have hInt11 : (7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1185587183462280988988715367184721213249673424582228507146624616930570719142681362642957441 : Int) * (32997677520522863580961 : Int) * (11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625 : Int) = (39121623552353325518562854921605653192821248232404601768316194628616766147317043547130879906369318098888780880801 : Int) * 7258360081584349635027605344405464946522303740373067145872356682188393246329467220168949062890625 * 1641381852120386149685025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F03LogP4 * (q11EdgeS005G010082F03LogY ^ 2)) = N3.frac (39121623552353325518562854921605653192821248232404601768316194628616766147317043547130879906369318098888780880801) (11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39121623552353325518562854921605653192821248232404601768316194628616766147317043547130879906369318098888780880801 : Int) * 11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625 = (39121623552353325518562854921605653192821248232404601768316194628616766147317043547130879906369318098888780880801 : Int) * 11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F03LogP4 * (q11EdgeS005G010082F03LogY ^ 2)) = q11EdgeS005G010082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 4 q11EdgeS005G010082F03LogP4 q11EdgeS005G010082F03LogP5 q11EdgeS005G010082F03LogP4_exact hBridge19
theorem q11EdgeS005G010082F03LogP6_exact : (q11EdgeS005G010082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F03LogP6 := by
  have hBridge1 : q11EdgeS005G010082F03LogP6 = N3.frac (1290922718059847144744715517993040901268344182933057044184084505389049171389267812001931405435862982094618563903977653979723282554029761) (19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625) := by simp only [q11EdgeS005G010082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F03LogP5 = N3.frac (39121623552353325518562854921605653192821248232404601768316194628616766147317043547130879906369318098888780880801) (11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625) := by simp only [q11EdgeS005G010082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge10 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge9.trans hBridge8
  have hInt11 : (11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39121623552353325518562854921605653192821248232404601768316194628616766147317043547130879906369318098888780880801 : Int) * (32997677520522863580961 : Int) * (19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625 : Int) = (1290922718059847144744715517993040901268344182933057044184084505389049171389267812001931405435862982094618563903977653979723282554029761 : Int) * 11913740514067596921406558717443187917683437843197736837715573463374014907688841799653518393165796725492295483759775390625 * 1641381852120386149685025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F03LogP5 * (q11EdgeS005G010082F03LogY ^ 2)) = N3.frac (1290922718059847144744715517993040901268344182933057044184084505389049171389267812001931405435862982094618563903977653979723282554029761) (19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1290922718059847144744715517993040901268344182933057044184084505389049171389267812001931405435862982094618563903977653979723282554029761 : Int) * 19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625 = (1290922718059847144744715517993040901268344182933057044184084505389049171389267812001931405435862982094618563903977653979723282554029761 : Int) * 19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F03LogP5 * (q11EdgeS005G010082F03LogY ^ 2)) = q11EdgeS005G010082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03LogY ^ 2) 5 q11EdgeS005G010082F03LogP5 q11EdgeS005G010082F03LogP6 q11EdgeS005G010082F03LogP5_exact hBridge19
def q11EdgeS005G010082F03LogPositive : QI := ⟨((1681200869061 : Rat) / 549755813888), ((3362401738165 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082F03LogPositive_exact : logPos q11EdgeS005G010082F03LogArgument q11EdgeS005G010082F03LogK = q11EdgeS005G010082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082F03LogArgument q11EdgeS005G010082F03LogK q11EdgeS005G010082F03LogDown q11EdgeS005G010082F03LogUp q11EdgeS005G010082F03LogY q11EdgeS005G010082F03LogH0 q11EdgeS005G010082F03LogP6 q11EdgeS005G010082F03LogPositive
    q11EdgeS005G010082F03LogDown_exact q11EdgeS005G010082F03LogUp_exact q11EdgeS005G010082F03LogY_exact q11EdgeS005G010082F03LogH0_exact q11EdgeS005G010082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F03LogDown = N3.frac (731408442607) (549755813888) := by simp only [q11EdgeS005G010082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F03LogUp = N3.frac (1462816885215) (1099511627776) := by simp only [q11EdgeS005G010082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F03LogY = N3.frac (181652628719) (1281164256495) := by simp only [q11EdgeS005G010082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082F03LogH0 = N3.frac (923580650494603973476175178653043658428386899899856316059141061066865859242864623000548203542018300294718478501490667899932) (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125) := by simp only [q11EdgeS005G010082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F03LogP6 = N3.frac (1290922718059847144744715517993040901268344182933057044184084505389049171389267812001931405435862982094618563903977653979723282554029761) (19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625) := by simp only [q11EdgeS005G010082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (731408442607 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1281164256495 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1281164256495 ≤ (181652628719 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G010082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (181652628719 : Int) * (923580650494603973476175178653043658428386899899856316059141061066865859242864623000548203542018300294718478501490667899932 : Int) * (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 : Int) = (167770852996348799306809773520064834203789220577592017662538268412027089962021001811898490551480691019339944051859867784069679041347108 : Int) * 1281164256495 * 917358019583204962948305021243125469661624713926225736504099156679799147892040818573320916273766347862906752249502705078125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0) = N3.frac (167770852996348799306809773520064834203789220577592017662538268412027089962021001811898490551480691019339944051859867784069679041347108) (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (167770852996348799306809773520064834203789220577592017662538268412027089962021001811898490551480691019339944051859867784069679041347108 : Int) * (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 : Int) = (335541705992697598613619547040129668407578441155184035325076536824054179924042003623796981102961382038679888103719735568139358082694216 : Int) * 1 * 1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) = N3.frac (335541705992697598613619547040129668407578441155184035325076536824054179924042003623796981102961382038679888103719735568139358082694216) (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (25053163795262227406681221554817709622374481882741420450247159830085196066102992470723895281537356505436928808775386255429297884101700347702340389281005859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (181652628719 : Int) * (1290922718059847144744715517993040901268344182933057044184084505389049171389267812001931405435862982094618563903977653979723282554029761 : Int) * (25053163795262227406681221554817709622374481882741420450247159830085196066102992470723895281537356505436928808775386255429297884101700347702340389281005859375 : Int) = (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159 : Int) * 1281164256495 * 19554997470661953636882884207285191337533157161904544779232749812499440281696221106003339695160605039805629196442083538108377051644854590087890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) = N3.frac (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159) (25053163795262227406681221554817709622374481882741420450247159830085196066102992470723895281537356505436928808775386255429297884101700347702340389281005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1281164256495 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (181652628719 : Int) * (181652628719 : Int) * (1641381852120386149685025 : Int) = (32997677520522863580961 : Int) * 1281164256495 * 1281164256495 := by decide +kernel
  have hBridge36 : (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) = N3.frac (32997677520522863580961) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G010082F03LogY ^ 2) = (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogY) := pow_two q11EdgeS005G010082F03LogY
  have hBridge38 : (q11EdgeS005G010082F03LogY ^ 2) = N3.frac (32997677520522863580961) (1641381852120386149685025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1641381852120386149685025 - (32997677520522863580961 : Int) * 1) * (1641381852120386149685025 : Int) = (1608384174599863286104064 : Int) * 1 * 1641381852120386149685025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2)) = N3.frac (1608384174599863286104064) (1641381852120386149685025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25053163795262227406681221554817709622374481882741420450247159830085196066102992470723895281537356505436928808775386255429297884101700347702340389281005859375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1641381852120386149685025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (24549505113574629375839120717725405974473523478566305193692121165882030012765649655471307480255020134787611064847781334852826648398909018507260723200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1608384174599863286104064 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159 : Int) * 1641381852120386149685025 * (24549505113574629375839120717725405974473523478566305193692121165882030012765649655471307480255020134787611064847781334852826648398909018507260723200000000000 : Int) = (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159 : Int) * 25053163795262227406681221554817709622374481882741420450247159830085196066102992470723895281537356505436928808775386255429297884101700347702340389281005859375 * (1608384174599863286104064 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))) = N3.frac (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159) (24549505113574629375839120717725405974473523478566305193692121165882030012765649655471307480255020134787611064847781334852826648398909018507260723200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (24549505113574629375839120717725405974473523478566305193692121165882030012765649655471307480255020134787611064847781334852826648398909018507260723200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159 : Int) * (12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000 : Int) = (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159 : Int) * 1 * 24549505113574629375839120717725405974473523478566305193692121165882030012765649655471307480255020134787611064847781334852826648398909018507260723200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2)))) = N3.frac (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159) (12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G010082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G010082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G010082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G010082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1462816885215 : Int) * 549755813888 - (731408442607 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G010082F03LogUp - q11EdgeS005G010082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1462816885214 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (731408442607 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1462816885214 : Int) = (1 : Int) * 1099511627776 * (731408442607 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G010082F03LogUp - q11EdgeS005G010082F03LogDown) / q11EdgeS005G010082F03LogDown) = N3.frac (1) (1462816885214) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (315051982290874410323268715877476043339076884641600916652382221628819385163825837245215112663272758396441008665546527130611275321119332404176512614400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((335541705992697598613619547040129668407578441155184035325076536824054179924042003623796981102961382038679888103719735568139358082694216 : Int) * 12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000 - (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159 : Int) * 1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875) * (315051982290874410323268715877476043339076884641600916652382221628819385163825837245215112663272758396441008665546527130611275321119332404176512614400000000000 : Int) = (89946661633463667292926925931489437512311532299465876224307558194868731345914083882859754754344065890732921279292086676426637389945783144748899529118505624223 : Int) * 1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 * 12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) = N3.frac (89946661633463667292926925931489437512311532299465876224307558194868731345914083882859754754344065890732921279292086676426637389945783144748899529118505624223) (315051982290874410323268715877476043339076884641600916652382221628819385163825837245215112663272758396441008665546527130611275321119332404176512614400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G010082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (315051982290874410323268715877476043339076884641600916652382221628819385163825837245215112663272758396441008665546527130611275321119332404176512614400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3076679514559320413313171053490976985733172701578133951683420133093939308240486691847803834602273031215244225249477804009875735557805980509536256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((89946661633463667292926925931489437512311532299465876224307558194868731345914083882859754754344065890732921279292086676426637389945783144748899529118505624223 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 315051982290874410323268715877476043339076884641600916652382221628819385163825837245215112663272758396441008665546527130611275321119332404176512614400000000000) * (3076679514559320413313171053490976985733172701578133951683420133093939308240486691847803834602273031215244225249477804009875735557805980509536256000000000000000000000 : Int) = (9408752291527630225752781502324852517303374734995381372534543249141302238758491344466442195167456159724938169721265838175796285706399266314763103164941627226951625383 : Int) * 315051982290874410323268715877476043339076884641600916652382221628819385163825837245215112663272758396441008665546527130611275321119332404176512614400000000000 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) + ((q11EdgeS005G010082F03LogK : Rat) * L2.lo)) = N3.frac (9408752291527630225752781502324852517303374734995381372534543249141302238758491344466442195167456159724938169721265838175796285706399266314763103164941627226951625383) (3076679514559320413313171053490976985733172701578133951683420133093939308240486691847803834602273031215244225249477804009875735557805980509536256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((335541705992697598613619547040129668407578441155184035325076536824054179924042003623796981102961382038679888103719735568139358082694216 : Int) * 12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000 + (234499505208647729406204060027267622863879662050242027678819080946357703778809263274844337702546676653789890916774227945651326200147098232209306159 : Int) * 1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875) * (189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000 : Int) = (53967996987300785136182505624604747556226762163887019325731989369428866500696267606103178161471645135678190408511980646092628654693530733813870343023150004231 : Int) * 1175286305099042436144859225661424022969033105851010067989807976587431388095041021855679878340912008933132461435249301884907276513671875 * 12274752556787314687919560358862702987236761739283152596846060582941015006382824827735653740127510067393805532423890667426413324199454509253630361600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) = N3.frac (53967996987300785136182505624604747556226762163887019325731989369428866500696267606103178161471645135678190408511980646092628654693530733813870343023150004231) (189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1462816885214 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((53967996987300785136182505624604747556226762163887019325731989369428866500696267606103178161471645135678190408511980646092628654693530733813870343023150004231 : Int) * 1462816885214 + (1 : Int) * 189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000) * (189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000 : Int) = (53967996987430009232024734496391201026760898487661502525997497068387790320747799164413887535645048433196768989431826118673758305207514936274507772783150004231 : Int) * 189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000 * 1462816885214 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) + ((q11EdgeS005G010082F03LogUp - q11EdgeS005G010082F03LogDown) / q11EdgeS005G010082F03LogDown)) = N3.frac (53967996987430009232024734496391201026760898487661502525997497068387790320747799164413887535645048433196768989431826118673758305207514936274507772783150004231) (189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G010082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (9230038543677961239939513160472930957199518104734401855050260399281817924721460075543411503806819093645732675748433412029627206673417941528608768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((53967996987430009232024734496391201026760898487661502525997497068387790320747799164413887535645048433196768989431826118673758305207514936274507772783150004231 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000) * (9230038543677961239939513160472930957199518104734401855050260399281817924721460075543411503806819093645732675748433412029627206673417941528608768000000000000000000000 : Int) = (28226256874941865719105253867081766394886189831259968301950638862394922034301112029815693831958998894611608087886865323754402250285084357271371102272302080287652904971 : Int) * 189031189374524646193961229526485626003446130784960549991429332977291631098295502347129067597963655037864605199327916278366765192671599442505907568640000000000 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) + ((q11EdgeS005G010082F03LogUp - q11EdgeS005G010082F03LogDown) / q11EdgeS005G010082F03LogDown)) + ((q11EdgeS005G010082F03LogK : Rat) * L2.hi)) = N3.frac (28226256874941865719105253867081766394886189831259968301950638862394922034301112029815693831958998894611608087886865323754402250285084357271371102272302080287652904971) (9230038543677961239939513160472930957199518104734401855050260399281817924721460075543411503806819093645732675748433412029627206673417941528608768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3076679514559320413313171053490976985733172701578133951683420133093939308240486691847803834602273031215244225249477804009875735557805980509536256000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3362401738122 : Int) * 3076679514559320413313171053490976985733172701578133951683420133093939308240486691847803834602273031215244225249477804009875735557805980509536256000000000000000000000 ≤ (9408752291527630225752781502324852517303374734995381372534543249141302238758491344466442195167456159724938169721265838175796285706399266314763103164941627226951625383 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (9408752291527630225752781502324852517303374734995381372534543249141302238758491344466442195167456159724938169721265838175796285706399266314763103164941627226951625383 : Int) * 1099511627776 < ((3362401738122 : Int)+1) * 3076679514559320413313171053490976985733172701578133951683420133093939308240486691847803834602273031215244225249477804009875735557805980509536256000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) + ((q11EdgeS005G010082F03LogK : Rat) * L2.lo))) = N3.frac (3362401738122) 1099511627776 := root129_rdn_cert (3362401738122 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9230038543677961239939513160472930957199518104734401855050260399281817924721460075543411503806819093645732675748433412029627206673417941528608768000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3362401738165 : Int)-1) * 9230038543677961239939513160472930957199518104734401855050260399281817924721460075543411503806819093645732675748433412029627206673417941528608768000000000000000000000 < (28226256874941865719105253867081766394886189831259968301950638862394922034301112029815693831958998894611608087886865323754402250285084357271371102272302080287652904971 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (28226256874941865719105253867081766394886189831259968301950638862394922034301112029815693831958998894611608087886865323754402250285084357271371102272302080287652904971 : Int) * 1099511627776 ≤ (3362401738165 : Int) * 9230038543677961239939513160472930957199518104734401855050260399281817924721460075543411503806819093645732675748433412029627206673417941528608768000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) + ((q11EdgeS005G010082F03LogUp - q11EdgeS005G010082F03LogDown) / q11EdgeS005G010082F03LogDown)) + ((q11EdgeS005G010082F03LogK : Rat) * L2.hi))) = N3.frac (3362401738165) 1099511627776 := root129_rup_cert (3362401738165 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G010082F03LogPositive.lo = N3.frac (1681200869061) (549755813888) := by simp only [q11EdgeS005G010082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G010082F03LogPositive.hi = N3.frac (3362401738165) (1099511627776) := by simp only [q11EdgeS005G010082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3362401738122 : Int) * 549755813888 = (1681200869061 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) + ((q11EdgeS005G010082F03LogK : Rat) * L2.lo))) = q11EdgeS005G010082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3362401738165 : Int) * 1099511627776 = (3362401738165 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082F03LogY * q11EdgeS005G010082F03LogP6) / ((1 : Rat) - (q11EdgeS005G010082F03LogY ^ 2))))) + ((q11EdgeS005G010082F03LogUp - q11EdgeS005G010082F03LogDown) / q11EdgeS005G010082F03LogDown)) + ((q11EdgeS005G010082F03LogK : Rat) * L2.hi))) = q11EdgeS005G010082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G010082F03LogValue : QI := ⟨((1681200869061 : Rat) / 549755813888), ((3362401738165 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082F03LogValue_exact : logI q11EdgeS005G010082F03LogArgument = q11EdgeS005G010082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082F03LogArgument q11EdgeS005G010082F03LogK q11EdgeS005G010082F03LogPositive q11EdgeS005G010082F03LogValue q11EdgeS005G010082F03LogK_exact q11EdgeS005G010082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F03LogArgument = N3.frac (2763932654692508160947706971836647126110085961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (2763932654692508160947706971836647126110085961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F03LogPositive.lo = N3.frac (1681200869061) (549755813888) := by simp only [q11EdgeS005G010082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082F03LogPositive.hi = N3.frac (3362401738165) (1099511627776) := by simp only [q11EdgeS005G010082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082F03LogValue.lo = N3.frac (1681200869061) (549755813888) := by simp only [q11EdgeS005G010082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082F03LogValue.hi = N3.frac (3362401738165) (1099511627776) := by simp only [q11EdgeS005G010082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1681200869061 : Int) * 549755813888 = (1681200869061 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F03LogPositive.lo = q11EdgeS005G010082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3362401738165 : Int) * 1099511627776 = (3362401738165 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082F03LogPositive.hi = q11EdgeS005G010082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082F03AtanMagnitude : Rat := ((50953473405678820298781 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082F03AtanReduced : Rat := ((12948984616150000000000 : Rat) / 50953473405678820298781)
def q11EdgeS005G010082F03AtanRatio : Rat := ((842465058921179701219 : Rat) / 216762878238865281195124)
def q11EdgeS005G010082F03AtanDown : Rat := ((1068333443 : Rat) / 274877906944)
def q11EdgeS005G010082F03AtanUp : Rat := ((4273333773 : Rat) / 1099511627776)
def q11EdgeS005G010082F03AtanIndex : Nat := 1
theorem q11EdgeS005G010082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082F03AtanArgument = q11EdgeS005G010082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082F03AtanArgument = N3.frac (50953473405678820298781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12948984616150000000000 ≤ (50953473405678820298781 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082F03AtanMagnitude = N3.frac (50953473405678820298781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50953473405678820298781 : Int) * 12948984616150000000000 = (50953473405678820298781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082F03AtanArgument = q11EdgeS005G010082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082F03AtanMagnitude = q11EdgeS005G010082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G010082F03AtanMagnitude = N3.frac (50953473405678820298781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12948984616150000000000 < (50953473405678820298781 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12948984616150000000000 * (50953473405678820298781 : Int) = (12948984616150000000000 : Int) * 1 * (50953473405678820298781 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G010082F03AtanMagnitude) = N3.frac (12948984616150000000000) (50953473405678820298781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G010082F03AtanReduced = N3.frac (12948984616150000000000) (50953473405678820298781) := by simp only [q11EdgeS005G010082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12948984616150000000000 : Int) * 50953473405678820298781 = (12948984616150000000000 : Int) * 50953473405678820298781 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G010082F03AtanMagnitude) = q11EdgeS005G010082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G010082F03AtanIndex_exact : atIdx q11EdgeS005G010082F03AtanReduced = q11EdgeS005G010082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G010082F03AtanReduced = N3.frac (12948984616150000000000) (50953473405678820298781) := by simp only [q11EdgeS005G010082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (50953473405678820298781 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 50953473405678820298781 ≤ (12948984616150000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (50953473405678820298781 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (12948984616150000000000 : Int) * 8 < (3 : Int) * 50953473405678820298781 := by decide +kernel
  have hBridge25 : q11EdgeS005G010082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G010082F03AtanIndex]
theorem q11EdgeS005G010082F03AtanRatio_exact : (q11EdgeS005G010082F03AtanReduced - (q11EdgeS005G010082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082F03AtanReduced * ((q11EdgeS005G010082F03AtanIndex : Rat) / 4)) = q11EdgeS005G010082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G010082F03AtanReduced = N3.frac (12948984616150000000000) (50953473405678820298781) := by simp only [q11EdgeS005G010082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G010082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G010082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (203813893622715281195124 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12948984616150000000000 : Int) * 4 - (1 : Int) * 50953473405678820298781) * (203813893622715281195124 : Int) = (842465058921179701219 : Int) * 50953473405678820298781 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082F03AtanReduced - ((q11EdgeS005G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (842465058921179701219) (203813893622715281195124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12948984616150000000000 : Int) * (1 : Int) * (50953473405678820298781 : Int) = (3237246154037500000000 : Int) * 50953473405678820298781 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F03AtanReduced * ((q11EdgeS005G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3237246154037500000000) (50953473405678820298781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 50953473405678820298781 + (3237246154037500000000 : Int) * 1) * (50953473405678820298781 : Int) = (54190719559716320298781 : Int) * 1 * 50953473405678820298781 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082F03AtanReduced * ((q11EdgeS005G010082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (54190719559716320298781) (50953473405678820298781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (203813893622715281195124 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (50953473405678820298781 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (216762878238865281195124 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54190719559716320298781 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (842465058921179701219 : Int) * 50953473405678820298781 * (216762878238865281195124 : Int) = (842465058921179701219 : Int) * 203813893622715281195124 * (54190719559716320298781 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082F03AtanReduced - ((q11EdgeS005G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F03AtanReduced * ((q11EdgeS005G010082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (842465058921179701219) (216762878238865281195124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082F03AtanRatio = N3.frac (842465058921179701219) (216762878238865281195124) := by simp only [q11EdgeS005G010082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (216762878238865281195124 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (216762878238865281195124 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (842465058921179701219 : Int) * 216762878238865281195124 = (842465058921179701219 : Int) * 216762878238865281195124 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082F03AtanReduced - ((q11EdgeS005G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F03AtanReduced * ((q11EdgeS005G010082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082F03AtanDown_exact : rdn q11EdgeS005G010082F03AtanRatio = q11EdgeS005G010082F03AtanDown := by
  have hBridge1 : q11EdgeS005G010082F03AtanRatio = N3.frac (842465058921179701219) (216762878238865281195124) := by simp only [q11EdgeS005G010082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (216762878238865281195124 : Nat) := by decide +kernel
  have hInt3 : (4273333772 : Int) * 216762878238865281195124 ≤ (842465058921179701219 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (842465058921179701219 : Int) * 1099511627776 < ((4273333772 : Int)+1) * 216762878238865281195124 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082F03AtanRatio) = N3.frac (4273333772) 1099511627776 := root129_rdn_cert (4273333772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4273333772 : Int) * 274877906944 = (1068333443 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082F03AtanRatio) = q11EdgeS005G010082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082F03AtanUp_exact : rup q11EdgeS005G010082F03AtanRatio = q11EdgeS005G010082F03AtanUp := by
  have hBridge1 : q11EdgeS005G010082F03AtanRatio = N3.frac (842465058921179701219) (216762878238865281195124) := by simp only [q11EdgeS005G010082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (216762878238865281195124 : Nat) := by decide +kernel
  have hInt3 : ((4273333773 : Int)-1) * 216762878238865281195124 < (842465058921179701219 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (842465058921179701219 : Int) * 1099511627776 ≤ (4273333773 : Int) * 216762878238865281195124 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082F03AtanRatio) = N3.frac (4273333773) 1099511627776 := root129_rup_cert (4273333773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F03AtanUp = N3.frac (4273333773) (1099511627776) := by simp only [q11EdgeS005G010082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4273333773 : Int) * 1099511627776 = (4273333773 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082F03AtanRatio) = q11EdgeS005G010082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082F03AtanH0 : Rat := ((8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G010082F03AtanH1 : Rat := ((37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G010082F03AtanH2 : Rat := ((298928663323321658421599118602022708055010694738568664763237544875091453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G010082F03AtanH3 : Rat := ((565183446149550850722495406507029219467297542639 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G010082F03AtanH4 : Rat := ((831126228957948667502255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G010082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F03AtanP1 : Rat := ((1141336345432234249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G010082F03AtanP2 : Rat := ((1302648653404608341061786256008594001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G010082F03AtanP3 : Rat := ((1486760253459036852559174724042060010654662710568140249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G010082F03AtanP4 : Rat := ((1696893514216839430117108821983787013737355848405884200291774368853188001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G010082F03AtanP5 : Rat := ((1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G010082F03AtanP6 : Rat := ((2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G010082F03AtanH6_exact : hsum (-q11EdgeS005G010082F03AtanDown ^ 2) 6 0 = q11EdgeS005G010082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge8 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (-1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082F03AtanH5_exact : hsum (-q11EdgeS005G010082F03AtanDown ^ 2) 5 1 = q11EdgeS005G010082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge8 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (-1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1141336345432234249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH6)) = q11EdgeS005G010082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F03AtanDown ^ 2) 5 0 q11EdgeS005G010082F03AtanH6 q11EdgeS005G010082F03AtanH5 q11EdgeS005G010082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfb8e4edacc88649 : q11EdgeS005G010082F03AtanH4 = N3.frac (831126228957948667502255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanH4_exact : hsum (-q11EdgeS005G010082F03AtanDown ^ 2) 4 2 = q11EdgeS005G010082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge8 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (-1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F03AtanH4 = N3.frac (831126228957948667502255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dfb8e4edacc88649
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1141336345432234249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1141336345432234249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH5) = N3.frac (-1141336345432234249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1141336345432234249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831126228957948667502255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH5)) = N3.frac (831126228957948667502255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831126228957948667502255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831126228957948667502255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH5)) = q11EdgeS005G010082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F03AtanDown ^ 2) 4 1 q11EdgeS005G010082F03AtanH5 q11EdgeS005G010082F03AtanH4 q11EdgeS005G010082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af88ef922686b4b8 : q11EdgeS005G010082F03AtanH3 = N3.frac (565183446149550850722495406507029219467297542639) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanH3_exact : hsum (-q11EdgeS005G010082F03AtanDown ^ 2) 3 3 = q11EdgeS005G010082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge8 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (-1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F03AtanH3 = N3.frac (565183446149550850722495406507029219467297542639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_af88ef922686b4b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F03AtanH4 = N3.frac (831126228957948667502255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dfb8e4edacc88649
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1141336345432234249 : Int) * (831126228957948667502255 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-948594572751739512262484995836362895731495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH4) = N3.frac (-948594572751739512262484995836362895731495) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-948594572751739512262484995836362895731495 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565183446149550850722495406507029219467297542639 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH4)) = N3.frac (565183446149550850722495406507029219467297542639) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565183446149550850722495406507029219467297542639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565183446149550850722495406507029219467297542639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH4)) = q11EdgeS005G010082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F03AtanDown ^ 2) 3 2 q11EdgeS005G010082F03AtanH4 q11EdgeS005G010082F03AtanH3 q11EdgeS005G010082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f268788de029850 : q11EdgeS005G010082F03AtanH2 = N3.frac (298928663323321658421599118602022708055010694738568664763237544875091453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanH2_exact : hsum (-q11EdgeS005G010082F03AtanDown ^ 2) 2 4 = q11EdgeS005G010082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge8 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (-1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F03AtanH2 = N3.frac (298928663323321658421599118602022708055010694738568664763237544875091453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8f268788de029850
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F03AtanH3 = N3.frac (565183446149550850722495406507029219467297542639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_af88ef922686b4b8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1141336345432234249 : Int) * (565183446149550850722495406507029219467297542639 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-645064408927124333748936570191370855592523712240581447857113643111 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH3) = N3.frac (-645064408927124333748936570191370855592523712240581447857113643111) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-645064408927124333748936570191370855592523712240581447857113643111 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298928663323321658421599118602022708055010694738568664763237544875091453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH3)) = N3.frac (298928663323321658421599118602022708055010694738568664763237544875091453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298928663323321658421599118602022708055010694738568664763237544875091453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298928663323321658421599118602022708055010694738568664763237544875091453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH3)) = q11EdgeS005G010082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F03AtanDown ^ 2) 2 3 q11EdgeS005G010082F03AtanH3 q11EdgeS005G010082F03AtanH2 q11EdgeS005G010082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3cf7ed6addca738 : q11EdgeS005G010082F03AtanH1 = N3.frac (37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanH1_exact : hsum (-q11EdgeS005G010082F03AtanDown ^ 2) 1 5 = q11EdgeS005G010082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge8 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (-1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F03AtanH1 = N3.frac (37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b3cf7ed6addca738
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F03AtanH2 = N3.frac (298928663323321658421599118602022708055010694738568664763237544875091453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8f268788de029850
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1141336345432234249 : Int) * (298928663323321658421599118602022708055010694738568664763237544875091453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-341178148142382701178376188293748527626515180365932488699697307983381103525448237993773797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH2) = N3.frac (-341178148142382701178376188293748527626515180365932488699697307983381103525448237993773797) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-341178148142382701178376188293748527626515180365932488699697307983381103525448237993773797 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH2)) = N3.frac (37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH2)) = q11EdgeS005G010082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F03AtanDown ^ 2) 1 4 q11EdgeS005G010082F03AtanH2 q11EdgeS005G010082F03AtanH1 q11EdgeS005G010082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e2a58c2fe97d499f : q11EdgeS005G010082F03AtanH0 = N3.frac (8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanH0_exact : hsum (-q11EdgeS005G010082F03AtanDown ^ 2) 0 6 = q11EdgeS005G010082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge8 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (-1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F03AtanH0 = N3.frac (8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2a58c2fe97d499f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F03AtanH1 = N3.frac (37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b3cf7ed6addca738
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1141336345432234249 : Int) * (37644083664513160491539697945617014667703509399766135979267175806760983038522936882031189734683 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-42964560876800719031836336151331664485858726138519036433422150774391433974981065605760873960263767843182215758067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH1) = N3.frac (-42964560876800719031836336151331664485858726138519036433422150774391433974981065605760873960263767843182215758067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-42964560876800719031836336151331664485858726138519036433422150774391433974981065605760873960263767843182215758067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH1)) = N3.frac (8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F03AtanDown ^ 2)) * q11EdgeS005G010082F03AtanH1)) = q11EdgeS005G010082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F03AtanDown ^ 2) 0 5 q11EdgeS005G010082F03AtanH1 q11EdgeS005G010082F03AtanH0 q11EdgeS005G010082F03AtanH1_exact hBridge33
theorem q11EdgeS005G010082F03AtanP0_exact : (q11EdgeS005G010082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G010082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_88742d98a6ed0813 : q11EdgeS005G010082F03AtanP1 = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanP1_exact : (q11EdgeS005G010082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G010082F03AtanP1 = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_88742d98a6ed0813
  have hBridge2 : q11EdgeS005G010082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge10 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1141336345432234249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F03AtanP0 * (q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1141336345432234249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1141336345432234249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F03AtanP0 * (q11EdgeS005G010082F03AtanDown ^ 2)) = q11EdgeS005G010082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03AtanDown ^ 2) 0 q11EdgeS005G010082F03AtanP0 q11EdgeS005G010082F03AtanP1 q11EdgeS005G010082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_209eaf7d3b012fef : q11EdgeS005G010082F03AtanP2 = N3.frac (1302648653404608341061786256008594001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanP2_exact : (q11EdgeS005G010082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G010082F03AtanP2 = N3.frac (1302648653404608341061786256008594001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_209eaf7d3b012fef
  have hBridge2 : q11EdgeS005G010082F03AtanP1 = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_88742d98a6ed0813
  have hBridge3 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge10 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1141336345432234249 : Int) * (1141336345432234249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1302648653404608341061786256008594001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F03AtanP1 * (q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (1302648653404608341061786256008594001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1302648653404608341061786256008594001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1302648653404608341061786256008594001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F03AtanP1 * (q11EdgeS005G010082F03AtanDown ^ 2)) = q11EdgeS005G010082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03AtanDown ^ 2) 1 q11EdgeS005G010082F03AtanP1 q11EdgeS005G010082F03AtanP2 q11EdgeS005G010082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b4baad8edb2a3acd : q11EdgeS005G010082F03AtanP3 = N3.frac (1486760253459036852559174724042060010654662710568140249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanP3_exact : (q11EdgeS005G010082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G010082F03AtanP3 = N3.frac (1486760253459036852559174724042060010654662710568140249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b4baad8edb2a3acd
  have hBridge2 : q11EdgeS005G010082F03AtanP2 = N3.frac (1302648653404608341061786256008594001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_209eaf7d3b012fef
  have hBridge3 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge10 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1302648653404608341061786256008594001 : Int) * (1141336345432234249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1486760253459036852559174724042060010654662710568140249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F03AtanP2 * (q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (1486760253459036852559174724042060010654662710568140249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1486760253459036852559174724042060010654662710568140249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1486760253459036852559174724042060010654662710568140249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F03AtanP2 * (q11EdgeS005G010082F03AtanDown ^ 2)) = q11EdgeS005G010082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03AtanDown ^ 2) 2 q11EdgeS005G010082F03AtanP2 q11EdgeS005G010082F03AtanP3 q11EdgeS005G010082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24d943c528d378e3 : q11EdgeS005G010082F03AtanP4 = N3.frac (1696893514216839430117108821983787013737355848405884200291774368853188001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanP4_exact : (q11EdgeS005G010082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G010082F03AtanP4 = N3.frac (1696893514216839430117108821983787013737355848405884200291774368853188001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_24d943c528d378e3
  have hBridge2 : q11EdgeS005G010082F03AtanP3 = N3.frac (1486760253459036852559174724042060010654662710568140249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b4baad8edb2a3acd
  have hBridge3 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge10 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1486760253459036852559174724042060010654662710568140249 : Int) * (1141336345432234249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1696893514216839430117108821983787013737355848405884200291774368853188001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F03AtanP3 * (q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (1696893514216839430117108821983787013737355848405884200291774368853188001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1696893514216839430117108821983787013737355848405884200291774368853188001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1696893514216839430117108821983787013737355848405884200291774368853188001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F03AtanP3 * (q11EdgeS005G010082F03AtanDown ^ 2)) = q11EdgeS005G010082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03AtanDown ^ 2) 3 q11EdgeS005G010082F03AtanP3 q11EdgeS005G010082F03AtanP4 q11EdgeS005G010082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b9923e56cc759d68 : q11EdgeS005G010082F03AtanP5 = N3.frac (1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanP5_exact : (q11EdgeS005G010082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G010082F03AtanP5 = N3.frac (1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b9923e56cc759d68
  have hBridge2 : q11EdgeS005G010082F03AtanP4 = N3.frac (1696893514216839430117108821983787013737355848405884200291774368853188001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_24d943c528d378e3
  have hBridge3 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge10 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1696893514216839430117108821983787013737355848405884200291774368853188001 : Int) * (1141336345432234249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F03AtanP4 * (q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F03AtanP4 * (q11EdgeS005G010082F03AtanDown ^ 2)) = q11EdgeS005G010082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03AtanDown ^ 2) 4 q11EdgeS005G010082F03AtanP4 q11EdgeS005G010082F03AtanP5 q11EdgeS005G010082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0873919ca6ddf45 : q11EdgeS005G010082F03AtanP6 = N3.frac (2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanP6_exact : (q11EdgeS005G010082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G010082F03AtanP6 = N3.frac (2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d0873919ca6ddf45
  have hBridge2 : q11EdgeS005G010082F03AtanP5 = N3.frac (1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b9923e56cc759d68
  have hBridge3 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1068333443 : Int) * (1068333443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1141336345432234249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F03AtanDown ^ 2) = (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanDown) := pow_two q11EdgeS005G010082F03AtanDown
  have hBridge10 : (q11EdgeS005G010082F03AtanDown ^ 2) = N3.frac (1141336345432234249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1936726242103908546372230319080487633238895384042664638035736896205660109857903051868046249 : Int) * (1141336345432234249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F03AtanP5 * (q11EdgeS005G010082F03AtanDown ^ 2)) = N3.frac (2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F03AtanP5 * (q11EdgeS005G010082F03AtanDown ^ 2)) = q11EdgeS005G010082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F03AtanDown ^ 2) 5 q11EdgeS005G010082F03AtanP5 q11EdgeS005G010082F03AtanP6 q11EdgeS005G010082F03AtanP5_exact hBridge19
def q11EdgeS005G010082F03AtanSeries : QI := ⟨((8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157 : Rat) / (45045 * 2 ^ 494)), ((8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G010082F03AtanShifted : QI := ⟨((54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G010082F03AtanPositive : QI := ⟨((290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G010082F03AtanValue : QI := ⟨((1453478625257 : Rat) / 1099511627776), ((1453478625259 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f6f9d7eee5ab6055 : q11EdgeS005G010082F03AtanSeries.lo = N3.frac (8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7058e2c49181afed : q11EdgeS005G010082F03AtanSeries.hi = N3.frac (8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanSeries_exact : atser q11EdgeS005G010082F03AtanRatio = q11EdgeS005G010082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082F03AtanRatio q11EdgeS005G010082F03AtanDown q11EdgeS005G010082F03AtanUp q11EdgeS005G010082F03AtanH0 q11EdgeS005G010082F03AtanP6 q11EdgeS005G010082F03AtanSeries
    q11EdgeS005G010082F03AtanDown_exact q11EdgeS005G010082F03AtanUp_exact q11EdgeS005G010082F03AtanH0_exact q11EdgeS005G010082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F03AtanDown = N3.frac (1068333443) (274877906944) := by simp only [q11EdgeS005G010082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F03AtanUp = N3.frac (4273333773) (1099511627776) := by simp only [q11EdgeS005G010082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F03AtanH0 = N3.frac (8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2a58c2fe97d499f
  have hBridge7 : q11EdgeS005G010082F03AtanP6 = N3.frac (2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d0873919ca6ddf45
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (1068333443 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1068333443 : Int) * (8532954002345802603690147785351200032998095177034034774991118868206189729705889691968796274949554279694342191935061773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (9116040128286721372198660088703072495434568632922464899347992314892981907847932511999233572982431974941241581530151376366774439 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanH0) = N3.frac (9116040128286721372198660088703072495434568632922464899347992314892981907847932511999233572982431974941241581530151376366774439) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1068333443 : Int) * (2210456051265579503305119452383390162561366312167427565947703662277246050590561985717109550463612922533782001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2361504123848741058156188144091021768381514171062040683982019811464359493785567269506076470054973839749807608939759443 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanP6) = N3.frac (2361504123848741058156188144091021768381514171062040683982019811464359493785567269506076470054973839749807608939759443) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2361504123848741058156188144091021768381514171062040683982019811464359493785567269506076470054973839749807608939759443 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2361504123848741058156188144091021768381514171062040683982019811464359493785567269506076470054973839749807608939759443 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanP6) / (13 : Rat)) = N3.frac (2361504123848741058156188144091021768381514171062040683982019811464359493785567269506076470054973839749807608939759443) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((9116040128286721372198660088703072495434568632922464899347992314892981907847932511999233572982431974941241581530151376366774439 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2361504123848741058156188144091021768381514171062040683982019811464359493785567269506076470054973839749807608939759443 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanH0) - ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanP6) / (13 : Rat))) = N3.frac (8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((9116040128286721372198660088703072495434568632922464899347992314892981907847932511999233572982431974941241581530151376366774439 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2361504123848741058156188144091021768381514171062040683982019811464359493785567269506076470054973839749807608939759443 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (8954250730529710061907196950947972317673897672027832948601782201516686172575419713205136359237749002044965419433555583714366670662311544613280453911147 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanH0) + ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanP6) / (13 : Rat))) = N3.frac (8954250730529710061907196950947972317673897672027832948601782201516686172575419713205136359237749002044965419433555583714366670662311544613280453911147) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((4273333773 : Int) * 274877906944 - (1068333443 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082F03AtanUp - q11EdgeS005G010082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8954250730529710061907196950947972317673897672027832948601782201516686172575419713205136359237749002044965419433555583714366670662311544613280453911147 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanH0) + ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F03AtanUp - q11EdgeS005G010082F03AtanDown)) = N3.frac (8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082F03AtanSeries.lo = N3.frac (8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f6f9d7eee5ab6055
  have hBridge52 : q11EdgeS005G010082F03AtanSeries.hi = N3.frac (8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7058e2c49181afed
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanH0) - ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanP6) / (13 : Rat))) = q11EdgeS005G010082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanH0) + ((q11EdgeS005G010082F03AtanDown * q11EdgeS005G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F03AtanUp - q11EdgeS005G010082F03AtanDown)) = q11EdgeS005G010082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_06371e0f7de8ec4e : q11EdgeS005G010082F03AtanShifted.lo = N3.frac (54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da03911bf54e1e37 : q11EdgeS005G010082F03AtanShifted.hi = N3.frac (54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanShifted_exact : atanS q11EdgeS005G010082F03AtanReduced = q11EdgeS005G010082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082F03AtanReduced q11EdgeS005G010082F03AtanRatio q11EdgeS005G010082F03AtanIndex q11EdgeS005G010082F03AtanSeries q11EdgeS005G010082F03AtanShifted
    q11EdgeS005G010082F03AtanIndex_exact q11EdgeS005G010082F03AtanRatio_exact q11EdgeS005G010082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F03AtanSeries.lo = N3.frac (8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f6f9d7eee5ab6055
  have hBridge9 : q11EdgeS005G010082F03AtanSeries.hi = N3.frac (8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7058e2c49181afed
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (8954250730529710061907196950931607094095625896494810564763231420661802279369959771265140961944300990753031438255878473776885701952845377883327920971157 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G010082F03AtanSeries.lo) = N3.frac (54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (8954250732625098883404516143574806936958068184025258554500037691140988637989301104121488964436358658326660127317366642002639309703339776956381073400427 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G010082F03AtanSeries.hi) = N3.frac (54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082F03AtanShifted.lo = N3.frac (54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06371e0f7de8ec4e
  have hBridge21 : q11EdgeS005G010082F03AtanShifted.hi = N3.frac (54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da03911bf54e1e37
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G010082F03AtanSeries.lo) = q11EdgeS005G010082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G010082F03AtanSeries.hi) = q11EdgeS005G010082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_879154d9bd8606e7 : q11EdgeS005G010082F03AtanPositive.lo = N3.frac (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56b38293b424fb82 : q11EdgeS005G010082F03AtanPositive.hi = N3.frac (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F03AtanPositive_exact : atanP q11EdgeS005G010082F03AtanMagnitude = q11EdgeS005G010082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082F03AtanMagnitude q11EdgeS005G010082F03AtanReduced q11EdgeS005G010082F03AtanShifted q11EdgeS005G010082F03AtanPositive
    q11EdgeS005G010082F03AtanReduced_exact q11EdgeS005G010082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F03AtanMagnitude = N3.frac (50953473405678820298781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12948984616150000000000 < (50953473405678820298781 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G010082F03AtanShifted.lo = N3.frac (54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06371e0f7de8ec4e
  have hBridge24 : q11EdgeS005G010082F03AtanShifted.hi = N3.frac (54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da03911bf54e1e37
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (54680029319246122361138526034609782889572243284994482992991005251558357757588700787165398103252176077265936513129301318065966414828123045350550859825415978953550874747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F03AtanShifted.hi) = N3.frac (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (54680029319046290510504415780270612119206223430763085067723855917546851268913542219953491542179127930639365634627206649492569594597216546414887480994130599036861527941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F03AtanShifted.lo) = N3.frac (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G010082F03AtanPositive.lo = N3.frac (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_879154d9bd8606e7
  have hBridge46 : q11EdgeS005G010082F03AtanPositive.hi = N3.frac (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_56b38293b424fb82
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F03AtanShifted.hi) = q11EdgeS005G010082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F03AtanShifted.lo) = q11EdgeS005G010082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G010082F03AtanValue_exact : atanI q11EdgeS005G010082F03AtanArgument = q11EdgeS005G010082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082F03AtanArgument q11EdgeS005G010082F03AtanMagnitude q11EdgeS005G010082F03AtanPositive q11EdgeS005G010082F03AtanValue
    q11EdgeS005G010082F03AtanMagnitude_exact q11EdgeS005G010082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F03AtanArgument = N3.frac (50953473405678820298781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12948984616150000000000 ≤ (50953473405678820298781 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F03AtanPositive.lo = N3.frac (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_879154d9bd8606e7
  have hBridge10 : q11EdgeS005G010082F03AtanPositive.hi = N3.frac (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_56b38293b424fb82
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1453478625257 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111731737999094244352720336423940170152475624230989381625892181910869347592736588731980709542734428738004704466181811691619933407539766387348200955317645503177601056768 rfl
  have hInt13 : (290451322903621141939043468222741950212770732062225320308816969424821459283938058667570804072661386570533865700745949116961949054873943367323395937703669659323457058693 : Int) * 1099511627776 < ((1453478625257 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107985704889943052620067237351111667726345630982047533202937076286513261743413946202893022351789002263392801959386565383888588568200141130810925572682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS005G010082F03AtanPositive.lo) = N3.frac (1453478625257) 1099511627776 := root129_rdn_cert (1453478625257 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1453478625259 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111731739690167427326376356272694637606317620821041097472497462389812094651555060160274349727692723093339961509995174261798392582022999328896069460381535917718963748863 rfl
  have hInt17 : (290451322903820973790776165691526307468000689785331977423478225034898150346757363525769623680415187391834805238720660940542333407232691751636601926413654576830942038139 : Int) * 1099511627776 ≤ (1453478625259 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107985703198869869646411217502357200272503634391995817356331795807570514684595474774599382166830707908057544915573202813710129393716908189263057067618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS005G010082F03AtanPositive.hi) = N3.frac (1453478625259) 1099511627776 := root129_rup_cert (1453478625259 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082F03AtanValue.lo = N3.frac (1453478625257) (1099511627776) := by simp only [q11EdgeS005G010082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082F03AtanValue.hi = N3.frac (1453478625259) (1099511627776) := by simp only [q11EdgeS005G010082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1453478625257 : Int) * 1099511627776 = (1453478625257 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082F03AtanPositive.lo) = q11EdgeS005G010082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1453478625259 : Int) * 1099511627776 = (1453478625259 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082F03AtanPositive.hi) = q11EdgeS005G010082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082F03 : EV := ⟨⟨((1063202970081 : Rat) / 274877906944), ((4252811880423 : Rat) / 1099511627776)⟩, ⟨((1681200869061 : Rat) / 1099511627776), ((3362401738165 : Rat) / 2199023255552)⟩, ⟨((1453478625257 : Rat) / 1099511627776), ((1453478625259 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G010082F03AtU_exact : edge q11EdgeS005G010082F03U q11EdgeS005G010082Y = q11EdgeS005G010082F03 := by
  refine q11Edge082_exact q11EdgeS005G010082F03U q11EdgeS005G010082Y q11EdgeS005G010082F03LogArgument q11EdgeS005G010082F03AtanArgument q11EdgeS005G010082F03LogValue q11EdgeS005G010082F03AtanValue q11EdgeS005G010082F03
    q11EdgeS005G010082F03LogArgument_exact q11EdgeS005G010082F03AtanArgument_exact q11EdgeS005G010082F03LogValue_exact q11EdgeS005G010082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F03U = N3.frac (50953473405678820298781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (50953473405678820298781 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082F03LogValue.lo = N3.frac (1681200869061) (549755813888) := by simp only [q11EdgeS005G010082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082F03LogValue.hi = N3.frac (3362401738165) (1099511627776) := by simp only [q11EdgeS005G010082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1681200869061 : Int) * (1099511627776 : Int) = (1681200869061 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.lo) = N3.frac (1681200869061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3362401738165 : Int) * (2199023255552 : Int) = (3362401738165 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.hi) = N3.frac (3362401738165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082F03AtanValue.lo = N3.frac (1453478625257) (1099511627776) := by simp only [q11EdgeS005G010082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082F03AtanValue.hi = N3.frac (1453478625259) (1099511627776) := by simp only [q11EdgeS005G010082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1681200869061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (581689241285 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.lo) - (1 : Rat)) = N3.frac (581689241285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2505754334423454421694434770944000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (50953473405678820298781 : Int) * (581689241285 : Int) * (2505754334423454421694434770944000 : Int) = (5927817457236947597998355380074717 : Int) * 11394851455513409845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.lo) - (1 : Rat))) = N3.frac (5927817457236947597998355380074717) (2505754334423454421694434770944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (1453478625257 : Int) * (19576205737683237669487771648 : Int) = (29407925559930849750157109375 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082F03AtanValue.lo) = N3.frac (29407925559930849750157109375) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2505754334423454421694434770944000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2505754334423454421694434770944000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5927817457236947597998355380074717 : Int) * 19576205737683237669487771648 + (29407925559930849750157109375 : Int) * 2505754334423454421694434770944000) * (2505754334423454421694434770944000 : Int) = (9692031928908096366018465380074717 : Int) * 2505754334423454421694434770944000 * 19576205737683237669487771648 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F03AtanValue.lo)) = N3.frac (9692031928908096366018465380074717) (2505754334423454421694434770944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3362401738165 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1163378482613 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.hi) - (1 : Rat)) = N3.frac (1163378482613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (50953473405678820298781 : Int) * (1163378482613 : Int) * (25057543344234544216944347709440000 : Int) = (59278174574560475336427743073594753 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.hi) - (1 : Rat))) = N3.frac (59278174574560475336427743073594753) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (1453478625259 : Int) * (19576205737683237669487771648 : Int) = (29407925559971315327082578125 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082F03AtanValue.hi) = N3.frac (29407925559971315327082578125) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((59278174574560475336427743073594753 : Int) * 19576205737683237669487771648 + (29407925559971315327082578125 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (96920319291323758955093443073594753 : Int) * 25057543344234544216944347709440000 * 19576205737683237669487771648 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F03AtanValue.hi)) = N3.frac (96920319291323758955093443073594753) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2505754334423454421694434770944000 : Nat) := by decide +kernel
  have hInt79 : (4252811880324 : Int) * 2505754334423454421694434770944000 ≤ (9692031928908096366018465380074717 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9692031928908096366018465380074717 : Int) * 1099511627776 < ((4252811880324 : Int)+1) * 2505754334423454421694434770944000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F03AtanValue.lo))) = N3.frac (4252811880324) 1099511627776 := root129_rdn_cert (4252811880324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt83 : ((4252811880423 : Int)-1) * 25057543344234544216944347709440000 < (96920319291323758955093443073594753 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (96920319291323758955093443073594753 : Int) * 1099511627776 ≤ (4252811880423 : Int) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F03AtanValue.hi))) = N3.frac (4252811880423) 1099511627776 := root129_rup_cert (4252811880423 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082F03.g.lo = N3.frac (1063202970081) (274877906944) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4252811880324 : Int) * 274877906944 = (1063202970081 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F03AtanValue.lo))) = q11EdgeS005G010082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082F03.g.hi = N3.frac (4252811880423) (1099511627776) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4252811880423 : Int) * 1099511627776 = (4252811880423 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F03AtanValue.hi))) = q11EdgeS005G010082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082F03.l.lo = N3.frac (1681200869061) (1099511627776) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1681200869061 : Int) * 1099511627776 = (1681200869061 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.lo) = q11EdgeS005G010082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082F03.l.hi = N3.frac (3362401738165) (2199023255552) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3362401738165 : Int) * 2199023255552 = (3362401738165 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F03LogValue.hi) = q11EdgeS005G010082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082F03.a.lo = N3.frac (1453478625257) (1099511627776) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1453478625257 : Int) * 1099511627776 = (1453478625257 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082F03AtanValue.lo = q11EdgeS005G010082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082F03.a.hi = N3.frac (1453478625259) (1099511627776) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1453478625259 : Int) * 1099511627776 = (1453478625259 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082F03AtanValue.hi = q11EdgeS005G010082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082F03_exact : edge (q11EdgeS005G010082X + frequencyEdge 3) q11EdgeS005G010082Y = q11EdgeS005G010082F03 := by
  rw [q11EdgeS005G010082F03U_exact]
  exact q11EdgeS005G010082F03AtU_exact

end Li2Lean.P0.Q11Data
end
