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

def q11EdgeS005G010082P08U : Rat := ((-3172071008009876464969 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082P08LogArgument : Rat := ((177738237069146156601201982582064283884170961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082P08AtanArgument : Rat := ((-3172071008009876464969 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082P08U_exact : q11EdgeS005G010082X - pinnedEdge 8 = q11EdgeS005G010082P08U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (40 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (-3172071008009876464969 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 8) = N3.frac (-3172071008009876464969) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P08U = N3.frac (-3172071008009876464969) (11394851455513409845000) := by simp only [q11EdgeS005G010082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3172071008009876464969 : Int) * 11394851455513409845000 = (-3172071008009876464969 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 8) = q11EdgeS005G010082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P08LogArgument_exact : q11EdgeS005G010082P08U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P08LogArgument := by
  have hBridge1 : q11EdgeS005G010082P08U = N3.frac (-3172071008009876464969) (11394851455513409845000) := by simp only [q11EdgeS005G010082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3172071008009876464969 : Int) * (-3172071008009876464969 : Int) * (129842639693216074863882738618942924025000000 : Int) = (10062034479856793760379482582064283884170961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P08U * q11EdgeS005G010082P08U) = N3.frac (10062034479856793760379482582064283884170961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08U ^ 2) = (q11EdgeS005G010082P08U * q11EdgeS005G010082P08U) := pow_two q11EdgeS005G010082P08U
  have hBridge8 : (q11EdgeS005G010082P08U ^ 2) = N3.frac (10062034479856793760379482582064283884170961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10062034479856793760379482582064283884170961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (177738237069146156601201982582064283884170961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P08U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (177738237069146156601201982582064283884170961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P08LogArgument = N3.frac (177738237069146156601201982582064283884170961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (177738237069146156601201982582064283884170961 : Int) * 129842639693216074863882738618942924025000000 = (177738237069146156601201982582064283884170961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P08U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P08AtanArgument_exact : q11EdgeS005G010082P08U / q11EdgeS005G010082Y = q11EdgeS005G010082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P08U = N3.frac (-3172071008009876464969) (11394851455513409845000) := by simp only [q11EdgeS005G010082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3172071008009876464969 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (-3172071008009876464969 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P08U / q11EdgeS005G010082Y) = N3.frac (-3172071008009876464969) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P08AtanArgument = N3.frac (-3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3172071008009876464969 : Int) * 12948984616150000000000 = (-3172071008009876464969 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P08U / q11EdgeS005G010082Y) = q11EdgeS005G010082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P08LogK : Int := 1
def q11EdgeS005G010082P08LogDown : Rat := ((376273269743 : Rat) / 549755813888)
def q11EdgeS005G010082P08LogUp : Rat := ((752546539487 : Rat) / 1099511627776)
def q11EdgeS005G010082P08LogY : Rat := ((-173482544145 : Rat) / 926029083631)
theorem q11EdgeS005G010082P08LogK_exact : logRed q11EdgeS005G010082P08LogArgument = q11EdgeS005G010082P08LogK := by
  have hBridge1 : q11EdgeS005G010082P08LogArgument = N3.frac (177738237069146156601201982582064283884170961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-36958483082198790345897992428941150912625359 : Int) * 177738237069146156601201982582064283884170961 + (50591513260208966446615320818035809694812628 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P08LogArgument.num = (177738237069146156601201982582064283884170961 : Int) ∧ q11EdgeS005G010082P08LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-36958483082198790345897992428941150912625359) (50591513260208966446615320818035809694812628) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 177738237069146156601201982582064283884170961 := by decide +kernel
  have hInt6 : (177738237069146156601201982582064283884170961 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 177738237069146156601201982582064283884170961 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 129842639693216074863882738618942924025000000 := by decide +kernel
  have hInt9 : (129842639693216074863882738618942924025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 129842639693216074863882738618942924025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (177738237069146156601201982582064283884170961 : Int) * 1 * (129842639693216074863882738618942924025000000 : Int) = (177738237069146156601201982582064283884170961 : Int) * 129842639693216074863882738618942924025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P08LogArgument / pow2z (0 : Int)) = N3.frac (177738237069146156601201982582064283884170961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 129842639693216074863882738618942924025000000 < (177738237069146156601201982582064283884170961 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G010082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 177738237069146156601201982582064283884170961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G010082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G010082P08LogDown_exact : rdn (q11EdgeS005G010082P08LogArgument / pow2z q11EdgeS005G010082P08LogK) = q11EdgeS005G010082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogArgument = N3.frac (177738237069146156601201982582064283884170961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (177738237069146156601201982582064283884170961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (177738237069146156601201982582064283884170961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P08LogArgument / pow2z q11EdgeS005G010082P08LogK) = N3.frac (177738237069146156601201982582064283884170961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : (752546539486 : Int) * 259685279386432149727765477237885848050000000 ≤ (177738237069146156601201982582064283884170961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (177738237069146156601201982582064283884170961 : Int) * 1099511627776 < ((752546539486 : Int)+1) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P08LogArgument / pow2z q11EdgeS005G010082P08LogK)) = N3.frac (752546539486) 1099511627776 := root129_rdn_cert (752546539486 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P08LogDown = N3.frac (376273269743) (549755813888) := by simp only [q11EdgeS005G010082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (752546539486 : Int) * 549755813888 = (376273269743 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P08LogArgument / pow2z q11EdgeS005G010082P08LogK)) = q11EdgeS005G010082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P08LogUp_exact : rup (q11EdgeS005G010082P08LogArgument / pow2z q11EdgeS005G010082P08LogK) = q11EdgeS005G010082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogArgument = N3.frac (177738237069146156601201982582064283884170961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (177738237069146156601201982582064283884170961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (177738237069146156601201982582064283884170961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P08LogArgument / pow2z q11EdgeS005G010082P08LogK) = N3.frac (177738237069146156601201982582064283884170961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : ((752546539487 : Int)-1) * 259685279386432149727765477237885848050000000 < (177738237069146156601201982582064283884170961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (177738237069146156601201982582064283884170961 : Int) * 1099511627776 ≤ (752546539487 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P08LogArgument / pow2z q11EdgeS005G010082P08LogK)) = N3.frac (752546539487) 1099511627776 := root129_rup_cert (752546539487 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P08LogUp = N3.frac (752546539487) (1099511627776) := by simp only [q11EdgeS005G010082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (752546539487 : Int) * 1099511627776 = (752546539487 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P08LogArgument / pow2z q11EdgeS005G010082P08LogK)) = q11EdgeS005G010082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P08LogY_exact : logCoordinate q11EdgeS005G010082P08LogDown = q11EdgeS005G010082P08LogY := by
  have hBridge1 : q11EdgeS005G010082P08LogDown = N3.frac (376273269743) (549755813888) := by simp only [q11EdgeS005G010082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((376273269743 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173482544145 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P08LogDown - (1 : Rat)) = N3.frac (-173482544145) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((376273269743 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926029083631 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P08LogDown + (1 : Rat)) = N3.frac (926029083631) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-173482544145 : Int) * 549755813888 * (926029083631 : Int) = (-173482544145 : Int) * 549755813888 * (926029083631 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P08LogDown - (1 : Rat)) / (q11EdgeS005G010082P08LogDown + (1 : Rat))) = N3.frac (-173482544145) (926029083631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P08LogDown = ((q11EdgeS005G010082P08LogDown - (1 : Rat)) / (q11EdgeS005G010082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P08LogDown = N3.frac (-173482544145) (926029083631) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-173482544145 : Int) * 926029083631 = (-173482544145 : Int) * 926029083631 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P08LogDown = q11EdgeS005G010082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P08LogH0 : Rat := ((36132389887680973809466395530187736578310768047639181273404508327929452445665340899227404958334822697254350776121079194652 : Rat) / 35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677)
def q11EdgeS005G010082P08LogH1 : Rat := ((42537195715642826252562788817720792370068807090260890544600361138530903075736943234890171995907437 : Rat) / 124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671)
def q11EdgeS005G010082P08LogH2 : Rat := ((49806917522807439339433333363175635553439791433889174488729552587161020512 : Rat) / 242777530623427423116141676880798362939911796072007753790947437633627433185)
def q11EdgeS005G010082P08LogH3 : Rat := ((8316077671396228938234560928770488939145006083831 : Rat) / 56622524973599026602751540349950004664856292331917)
def q11EdgeS005G010082P08LogH4 : Rat := ((9703694239142362377614996 : Rat) / 84895456509316489622271939)
def q11EdgeS005G010082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P08LogP1 : Rat := ((30096193123021873781025 : Rat) / 857529863730469592144161)
def q11EdgeS005G010082P08LogP2 : Rat := ((905780840498229128205117704244446329650050625 : Rat) / 735357467189597748087682342207142917725406393921)
def q11EdgeS005G010082P08LogP3 : Rat := ((27260555102767776233726847499737888933303438348813982047251414390625 : Rat) / 630590988632279021080887472417658085558212457329890269586876461386045281)
def q11EdgeS005G010082P08LogP4 : Rat := ((820438931013678396764430677090843937498897582233252691937055023446911219313377065062890625 : Rat) / 540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241)
def q11EdgeS005G010082P08LogP5 : Rat := ((24692088513433285285156702277402289183160040838811046320889905045392456118957057584175568951400614722384775390625 : Rat) / 463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801)
def q11EdgeS005G010082P08LogP6 : Rat := ((743137864511038243055622994511787086407105524980850332630039421615837718349530623667512739928730073926206957184715599414563340087890625 : Rat) / 397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961)
theorem q11EdgeS005G010082P08LogH6_exact : hsum (q11EdgeS005G010082P08LogY ^ 2) 6 0 = q11EdgeS005G010082P08LogH6 := by
  have hBridge1 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge8 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P08LogH5_exact : hsum (q11EdgeS005G010082P08LogY ^ 2) 5 1 = q11EdgeS005G010082P08LogH5 := by
  have hBridge1 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge8 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30096193123021873781025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857529863730469592144161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH6)) = q11EdgeS005G010082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 5 0 q11EdgeS005G010082P08LogH6 q11EdgeS005G010082P08LogH5 q11EdgeS005G010082P08LogH6_exact hBridge32
theorem q11EdgeS005G010082P08LogH4_exact : hsum (q11EdgeS005G010082P08LogY ^ 2) 4 2 = q11EdgeS005G010082P08LogH4 := by
  have hBridge1 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge8 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogH4 = N3.frac (9703694239142362377614996) (84895456509316489622271939) := by simp only [q11EdgeS005G010082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9432828501035165513585771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30096193123021873781025 : Int) * (1 : Int) * (9432828501035165513585771 : Int) = (30096193123021873781025 : Int) * 857529863730469592144161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH5) = N3.frac (30096193123021873781025) (9432828501035165513585771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9432828501035165513585771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (84895456509316489622271939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9432828501035165513585771 + (30096193123021873781025 : Int) * 9) * (84895456509316489622271939 : Int) = (9703694239142362377614996 : Int) * 9 * 9432828501035165513585771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH5)) = N3.frac (9703694239142362377614996) (84895456509316489622271939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84895456509316489622271939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (84895456509316489622271939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9703694239142362377614996 : Int) * 84895456509316489622271939 = (9703694239142362377614996 : Int) * 84895456509316489622271939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH5)) = q11EdgeS005G010082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 4 1 q11EdgeS005G010082P08LogH5 q11EdgeS005G010082P08LogH4 q11EdgeS005G010082P08LogH5_exact hBridge32
theorem q11EdgeS005G010082P08LogH3_exact : hsum (q11EdgeS005G010082P08LogY ^ 2) 3 3 = q11EdgeS005G010082P08LogH3 := by
  have hBridge1 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge8 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogH3 = N3.frac (8316077671396228938234560928770488939145006083831) (56622524973599026602751540349950004664856292331917) := by simp only [q11EdgeS005G010082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P08LogH4 = N3.frac (9703694239142362377614996) (84895456509316489622271939) := by simp only [q11EdgeS005G010082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (84895456509316489622271939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8088932139085575228964505764278572094979470333131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30096193123021873781025 : Int) * (9703694239142362377614996 : Int) * (8088932139085575228964505764278572094979470333131 : Int) = (32449361758664815610007880641702406309362250100 : Int) * 857529863730469592144161 * 84895456509316489622271939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH4) = N3.frac (32449361758664815610007880641702406309362250100) (8088932139085575228964505764278572094979470333131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8088932139085575228964505764278572094979470333131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (56622524973599026602751540349950004664856292331917 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8088932139085575228964505764278572094979470333131 + (32449361758664815610007880641702406309362250100 : Int) * 7) * (56622524973599026602751540349950004664856292331917 : Int) = (8316077671396228938234560928770488939145006083831 : Int) * 7 * 8088932139085575228964505764278572094979470333131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH4)) = N3.frac (8316077671396228938234560928770488939145006083831) (56622524973599026602751540349950004664856292331917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56622524973599026602751540349950004664856292331917 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56622524973599026602751540349950004664856292331917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8316077671396228938234560928770488939145006083831 : Int) * 56622524973599026602751540349950004664856292331917 = (8316077671396228938234560928770488939145006083831 : Int) * 56622524973599026602751540349950004664856292331917 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH4)) = q11EdgeS005G010082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 3 2 q11EdgeS005G010082P08LogH4 q11EdgeS005G010082P08LogH3 q11EdgeS005G010082P08LogH4_exact hBridge32
theorem q11EdgeS005G010082P08LogH2_exact : hsum (q11EdgeS005G010082P08LogY ^ 2) 2 4 = q11EdgeS005G010082P08LogH2 := by
  have hBridge1 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge8 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogH2 = N3.frac (49806917522807439339433333363175635553439791433889174488729552587161020512) (242777530623427423116141676880798362939911796072007753790947437633627433185) := by simp only [q11EdgeS005G010082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P08LogH3 = N3.frac (8316077671396228938234560928770488939145006083831) (56622524973599026602751540349950004664856292331917) := by simp only [q11EdgeS005G010082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56622524973599026602751540349950004664856292331917 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48555506124685484623228335376159672587982359214401550758189487526725486637 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30096193123021873781025 : Int) * (8316077671396228938234560928770488939145006083831 : Int) * (48555506124685484623228335376159672587982359214401550758189487526725486637 : Int) = (250282279624390943240999597403192593091486443897524746108013012087106775 : Int) * 857529863730469592144161 * 56622524973599026602751540349950004664856292331917 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH3) = N3.frac (250282279624390943240999597403192593091486443897524746108013012087106775) (48555506124685484623228335376159672587982359214401550758189487526725486637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48555506124685484623228335376159672587982359214401550758189487526725486637 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (242777530623427423116141676880798362939911796072007753790947437633627433185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48555506124685484623228335376159672587982359214401550758189487526725486637 + (250282279624390943240999597403192593091486443897524746108013012087106775 : Int) * 5) * (242777530623427423116141676880798362939911796072007753790947437633627433185 : Int) = (49806917522807439339433333363175635553439791433889174488729552587161020512 : Int) * 5 * 48555506124685484623228335376159672587982359214401550758189487526725486637 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH3)) = N3.frac (49806917522807439339433333363175635553439791433889174488729552587161020512) (242777530623427423116141676880798362939911796072007753790947437633627433185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242777530623427423116141676880798362939911796072007753790947437633627433185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (242777530623427423116141676880798362939911796072007753790947437633627433185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49806917522807439339433333363175635553439791433889174488729552587161020512 : Int) * 242777530623427423116141676880798362939911796072007753790947437633627433185 = (49806917522807439339433333363175635553439791433889174488729552587161020512 : Int) * 242777530623427423116141676880798362939911796072007753790947437633627433185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH3)) = q11EdgeS005G010082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 2 3 q11EdgeS005G010082P08LogH3 q11EdgeS005G010082P08LogH2 q11EdgeS005G010082P08LogH3_exact hBridge32
theorem q11EdgeS005G010082P08LogH1_exact : hsum (q11EdgeS005G010082P08LogY ^ 2) 1 5 = q11EdgeS005G010082P08LogH1 := by
  have hBridge1 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge8 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogH1 = N3.frac (42537195715642826252562788817720792370068807090260890544600361138530903075736943234890171995907437) (124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671) := by simp only [q11EdgeS005G010082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P08LogH2 = N3.frac (49806917522807439339433333363175635553439791433889174488729552587161020512) (242777530623427423116141676880798362939911796072007753790947437633627433185) := by simp only [q11EdgeS005G010082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (242777530623427423116141676880798362939911796072007753790947437633627433185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41637796550465525302297918452328917514329110561902162047155243560042422965622550762071114983076557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30096193123021873781025 : Int) * (49806917522807439339433333363175635553439791433889174488729552587161020512 : Int) * (41637796550465525302297918452328917514329110561902162047155243560042422965622550762071114983076557 : Int) = (299799721725766983421623455130624951913232176119576165815039192829493370038130824273019004276960 : Int) * 857529863730469592144161 * 242777530623427423116141676880798362939911796072007753790947437633627433185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH2) = N3.frac (299799721725766983421623455130624951913232176119576165815039192829493370038130824273019004276960) (41637796550465525302297918452328917514329110561902162047155243560042422965622550762071114983076557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41637796550465525302297918452328917514329110561902162047155243560042422965622550762071114983076557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41637796550465525302297918452328917514329110561902162047155243560042422965622550762071114983076557 + (299799721725766983421623455130624951913232176119576165815039192829493370038130824273019004276960 : Int) * 3) * (124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671 : Int) = (42537195715642826252562788817720792370068807090260890544600361138530903075736943234890171995907437 : Int) * 3 * 41637796550465525302297918452328917514329110561902162047155243560042422965622550762071114983076557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH2)) = N3.frac (42537195715642826252562788817720792370068807090260890544600361138530903075736943234890171995907437) (124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42537195715642826252562788817720792370068807090260890544600361138530903075736943234890171995907437 : Int) * 124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671 = (42537195715642826252562788817720792370068807090260890544600361138530903075736943234890171995907437 : Int) * 124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH2)) = q11EdgeS005G010082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 1 4 q11EdgeS005G010082P08LogH2 q11EdgeS005G010082P08LogH1 q11EdgeS005G010082P08LogH2_exact hBridge32
theorem q11EdgeS005G010082P08LogH0_exact : hsum (q11EdgeS005G010082P08LogY ^ 2) 0 6 = q11EdgeS005G010082P08LogH0 := by
  have hBridge1 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge8 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P08LogH0 = N3.frac (36132389887680973809466395530187736578310768047639181273404508327929452445665340899227404958334822697254350776121079194652) (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677) := by simp only [q11EdgeS005G010082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P08LogH1 = N3.frac (42537195715642826252562788817720792370068807090260890544600361138530903075736943234890171995907437) (124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671) := by simp only [q11EdgeS005G010082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30096193123021873781025 : Int) * (42537195715642826252562788817720792370068807090260890544600361138530903075736943234890171995907437 : Int) * (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 : Int) = (426735885723255046763721868430050163883279282079538610044910815936888098922217961269005712323446477448706272491035660975 : Int) * 857529863730469592144161 * 124913389651396575906893755356986752542987331685706486141465730680127268896867652286213344949229671 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH1) = N3.frac (426735885723255046763721868430050163883279282079538610044910815936888098922217961269005712323446477448706272491035660975) (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 + (426735885723255046763721868430050163883279282079538610044910815936888098922217961269005712323446477448706272491035660975 : Int) * 1) * (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 : Int) = (36132389887680973809466395530187736578310768047639181273404508327929452445665340899227404958334822697254350776121079194652 : Int) * 1 * 35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH1)) = N3.frac (36132389887680973809466395530187736578310768047639181273404508327929452445665340899227404958334822697254350776121079194652) (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36132389887680973809466395530187736578310768047639181273404508327929452445665340899227404958334822697254350776121079194652 : Int) * 35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 = (36132389887680973809466395530187736578310768047639181273404508327929452445665340899227404958334822697254350776121079194652 : Int) * 35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P08LogY ^ 2) * q11EdgeS005G010082P08LogH1)) = q11EdgeS005G010082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 0 5 q11EdgeS005G010082P08LogH1 q11EdgeS005G010082P08LogH0 q11EdgeS005G010082P08LogH1_exact hBridge32
theorem q11EdgeS005G010082P08LogP0_exact : (q11EdgeS005G010082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P08LogP0 := by
  have hBridge1 : q11EdgeS005G010082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P08LogP1_exact : (q11EdgeS005G010082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P08LogP1 := by
  have hBridge1 : q11EdgeS005G010082P08LogP1 = N3.frac (30096193123021873781025) (857529863730469592144161) := by simp only [q11EdgeS005G010082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge10 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30096193123021873781025 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 1 * 857529863730469592144161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P08LogP0 * (q11EdgeS005G010082P08LogY ^ 2)) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30096193123021873781025 : Int) * 857529863730469592144161 = (30096193123021873781025 : Int) * 857529863730469592144161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P08LogP0 * (q11EdgeS005G010082P08LogY ^ 2)) = q11EdgeS005G010082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 0 q11EdgeS005G010082P08LogP0 q11EdgeS005G010082P08LogP1 q11EdgeS005G010082P08LogP0_exact hBridge19
theorem q11EdgeS005G010082P08LogP2_exact : (q11EdgeS005G010082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P08LogP2 := by
  have hBridge1 : q11EdgeS005G010082P08LogP2 = N3.frac (905780840498229128205117704244446329650050625) (735357467189597748087682342207142917725406393921) := by simp only [q11EdgeS005G010082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P08LogP1 = N3.frac (30096193123021873781025) (857529863730469592144161) := by simp only [q11EdgeS005G010082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge10 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge9.trans hBridge8
  have hInt11 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (735357467189597748087682342207142917725406393921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30096193123021873781025 : Int) * (30096193123021873781025 : Int) * (735357467189597748087682342207142917725406393921 : Int) = (905780840498229128205117704244446329650050625 : Int) * 857529863730469592144161 * 857529863730469592144161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P08LogP1 * (q11EdgeS005G010082P08LogY ^ 2)) = N3.frac (905780840498229128205117704244446329650050625) (735357467189597748087682342207142917725406393921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (735357467189597748087682342207142917725406393921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (735357467189597748087682342207142917725406393921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (905780840498229128205117704244446329650050625 : Int) * 735357467189597748087682342207142917725406393921 = (905780840498229128205117704244446329650050625 : Int) * 735357467189597748087682342207142917725406393921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P08LogP1 * (q11EdgeS005G010082P08LogY ^ 2)) = q11EdgeS005G010082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 1 q11EdgeS005G010082P08LogP1 q11EdgeS005G010082P08LogP2 q11EdgeS005G010082P08LogP1_exact hBridge19
theorem q11EdgeS005G010082P08LogP3_exact : (q11EdgeS005G010082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P08LogP3 := by
  have hBridge1 : q11EdgeS005G010082P08LogP3 = N3.frac (27260555102767776233726847499737888933303438348813982047251414390625) (630590988632279021080887472417658085558212457329890269586876461386045281) := by simp only [q11EdgeS005G010082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P08LogP2 = N3.frac (905780840498229128205117704244446329650050625) (735357467189597748087682342207142917725406393921) := by simp only [q11EdgeS005G010082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge10 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge9.trans hBridge8
  have hInt11 : (735357467189597748087682342207142917725406393921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (630590988632279021080887472417658085558212457329890269586876461386045281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (905780840498229128205117704244446329650050625 : Int) * (30096193123021873781025 : Int) * (630590988632279021080887472417658085558212457329890269586876461386045281 : Int) = (27260555102767776233726847499737888933303438348813982047251414390625 : Int) * 735357467189597748087682342207142917725406393921 * 857529863730469592144161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P08LogP2 * (q11EdgeS005G010082P08LogY ^ 2)) = N3.frac (27260555102767776233726847499737888933303438348813982047251414390625) (630590988632279021080887472417658085558212457329890269586876461386045281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630590988632279021080887472417658085558212457329890269586876461386045281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (630590988632279021080887472417658085558212457329890269586876461386045281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27260555102767776233726847499737888933303438348813982047251414390625 : Int) * 630590988632279021080887472417658085558212457329890269586876461386045281 = (27260555102767776233726847499737888933303438348813982047251414390625 : Int) * 630590988632279021080887472417658085558212457329890269586876461386045281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P08LogP2 * (q11EdgeS005G010082P08LogY ^ 2)) = q11EdgeS005G010082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 2 q11EdgeS005G010082P08LogP2 q11EdgeS005G010082P08LogP3 q11EdgeS005G010082P08LogP2_exact hBridge19
theorem q11EdgeS005G010082P08LogP4_exact : (q11EdgeS005G010082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P08LogP4 := by
  have hBridge1 : q11EdgeS005G010082P08LogP4 = N3.frac (820438931013678396764430677090843937498897582233252691937055023446911219313377065062890625) (540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241) := by simp only [q11EdgeS005G010082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P08LogP3 = N3.frac (27260555102767776233726847499737888933303438348813982047251414390625) (630590988632279021080887472417658085558212457329890269586876461386045281) := by simp only [q11EdgeS005G010082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge10 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge9.trans hBridge8
  have hInt11 : (630590988632279021080887472417658085558212457329890269586876461386045281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27260555102767776233726847499737888933303438348813982047251414390625 : Int) * (30096193123021873781025 : Int) * (540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241 : Int) = (820438931013678396764430677090843937498897582233252691937055023446911219313377065062890625 : Int) * 630590988632279021080887472417658085558212457329890269586876461386045281 * 857529863730469592144161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P08LogP3 * (q11EdgeS005G010082P08LogY ^ 2)) = N3.frac (820438931013678396764430677090843937498897582233252691937055023446911219313377065062890625) (540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (820438931013678396764430677090843937498897582233252691937055023446911219313377065062890625 : Int) * 540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241 = (820438931013678396764430677090843937498897582233252691937055023446911219313377065062890625 : Int) * 540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P08LogP3 * (q11EdgeS005G010082P08LogY ^ 2)) = q11EdgeS005G010082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 3 q11EdgeS005G010082P08LogP3 q11EdgeS005G010082P08LogP4 q11EdgeS005G010082P08LogP3_exact hBridge19
theorem q11EdgeS005G010082P08LogP5_exact : (q11EdgeS005G010082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P08LogP5 := by
  have hBridge1 : q11EdgeS005G010082P08LogP5 = N3.frac (24692088513433285285156702277402289183160040838811046320889905045392456118957057584175568951400614722384775390625) (463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801) := by simp only [q11EdgeS005G010082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P08LogP4 = N3.frac (820438931013678396764430677090843937498897582233252691937055023446911219313377065062890625) (540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241) := by simp only [q11EdgeS005G010082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge10 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge9.trans hBridge8
  have hInt11 : (540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (820438931013678396764430677090843937498897582233252691937055023446911219313377065062890625 : Int) * (30096193123021873781025 : Int) * (463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801 : Int) = (24692088513433285285156702277402289183160040838811046320889905045392456118957057584175568951400614722384775390625 : Int) * 540750604551500328601271668212063863822455981323404701911107059221330168384708451455469025754241 * 857529863730469592144161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P08LogP4 * (q11EdgeS005G010082P08LogY ^ 2)) = N3.frac (24692088513433285285156702277402289183160040838811046320889905045392456118957057584175568951400614722384775390625) (463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24692088513433285285156702277402289183160040838811046320889905045392456118957057584175568951400614722384775390625 : Int) * 463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801 = (24692088513433285285156702277402289183160040838811046320889905045392456118957057584175568951400614722384775390625 : Int) * 463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P08LogP4 * (q11EdgeS005G010082P08LogY ^ 2)) = q11EdgeS005G010082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 4 q11EdgeS005G010082P08LogP4 q11EdgeS005G010082P08LogP5 q11EdgeS005G010082P08LogP4_exact hBridge19
theorem q11EdgeS005G010082P08LogP6_exact : (q11EdgeS005G010082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P08LogP6 := by
  have hBridge1 : q11EdgeS005G010082P08LogP6 = N3.frac (743137864511038243055622994511787086407105524980850332630039421615837718349530623667512739928730073926206957184715599414563340087890625) (397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961) := by simp only [q11EdgeS005G010082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P08LogP5 = N3.frac (24692088513433285285156702277402289183160040838811046320889905045392456118957057584175568951400614722384775390625) (463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801) := by simp only [q11EdgeS005G010082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge10 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge9.trans hBridge8
  have hInt11 : (463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24692088513433285285156702277402289183160040838811046320889905045392456118957057584175568951400614722384775390625 : Int) * (30096193123021873781025 : Int) * (397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961 : Int) = (743137864511038243055622994511787086407105524980850332630039421615837718349530623667512739928730073926206957184715599414563340087890625 : Int) * 463709792233217126788346411191658265122434919033242112511163604051851485022637960233225964233913976880592785761429136801 * 857529863730469592144161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P08LogP5 * (q11EdgeS005G010082P08LogY ^ 2)) = N3.frac (743137864511038243055622994511787086407105524980850332630039421615837718349530623667512739928730073926206957184715599414563340087890625) (397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (743137864511038243055622994511787086407105524980850332630039421615837718349530623667512739928730073926206957184715599414563340087890625 : Int) * 397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961 = (743137864511038243055622994511787086407105524980850332630039421615837718349530623667512739928730073926206957184715599414563340087890625 : Int) * 397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P08LogP5 * (q11EdgeS005G010082P08LogY ^ 2)) = q11EdgeS005G010082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08LogY ^ 2) 5 q11EdgeS005G010082P08LogP5 q11EdgeS005G010082P08LogP6 q11EdgeS005G010082P08LogP5_exact hBridge19
def q11EdgeS005G010082P08LogPositive : QI := ⟨((345234155877 : Rat) / 1099511627776), ((86308539369 : Rat) / 274877906944)⟩
theorem q11EdgeS005G010082P08LogPositive_exact : logPos q11EdgeS005G010082P08LogArgument q11EdgeS005G010082P08LogK = q11EdgeS005G010082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P08LogArgument q11EdgeS005G010082P08LogK q11EdgeS005G010082P08LogDown q11EdgeS005G010082P08LogUp q11EdgeS005G010082P08LogY q11EdgeS005G010082P08LogH0 q11EdgeS005G010082P08LogP6 q11EdgeS005G010082P08LogPositive
    q11EdgeS005G010082P08LogDown_exact q11EdgeS005G010082P08LogUp_exact q11EdgeS005G010082P08LogY_exact q11EdgeS005G010082P08LogH0_exact q11EdgeS005G010082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P08LogDown = N3.frac (376273269743) (549755813888) := by simp only [q11EdgeS005G010082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P08LogUp = N3.frac (752546539487) (1099511627776) := by simp only [q11EdgeS005G010082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P08LogY = N3.frac (-173482544145) (926029083631) := by simp only [q11EdgeS005G010082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P08LogH0 = N3.frac (36132389887680973809466395530187736578310768047639181273404508327929452445665340899227404958334822697254350776121079194652) (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677) := by simp only [q11EdgeS005G010082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P08LogP6 = N3.frac (743137864511038243055622994511787086407105524980850332630039421615837718349530623667512739928730073926206957184715599414563340087890625) (397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961) := by simp only [q11EdgeS005G010082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (376273269743 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926029083631 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-173482544145 : Int) * 1 < (0 : Int) * 926029083631 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082P08LogY) = N3.frac (173482544145) (926029083631) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173482544145) (926029083631))
  have hInt18 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-173482544145 : Int) * (36132389887680973809466395530187736578310768047639181273404508327929452445665340899227404958334822697254350776121079194652 : Int) * (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 : Int) = (-6268338923753966130577342781459824691084429067353419728295054930442041370350815716446692277078112764267175878811740133251256637912540 : Int) * 926029083631 * 35705654001957718762702673661757686414427488765559642663359597511992564346743122937958399246011376219805644503630043533677 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0) = N3.frac (-6268338923753966130577342781459824691084429067353419728295054930442041370350815716446692277078112764267175878811740133251256637912540) (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6268338923753966130577342781459824691084429067353419728295054930442041370350815716446692277078112764267175878811740133251256637912540 : Int) * (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 : Int) = (-12536677847507932261154685562919649382168858134706839456590109860884082740701631432893384554156225528534351757623480266502513275825080 : Int) * 1 * 33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) = N3.frac (-12536677847507932261154685562919649382168858134706839456590109860884082740701631432893384554156225528534351757623480266502513275825080) (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (368230830278663610918021828785979434324374569469527075739149654627828282637103694305929967733757092582939740294362289431612760892478839823916625982367577391 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (173482544145 : Int) * (743137864511038243055622994511787086407105524980850332630039421615837718349530623667512739928730073926206957184715599414563340087890625 : Int) * (368230830278663610918021828785979434324374569469527075739149654627828282637103694305929967733757092582939740294362289431612760892478839823916625982367577391 : Int) = (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625 : Int) * 926029083631 * 397644994944235049589916078796352866386028948056205713698609452079169438326536639370197132665176458471135722417775996119547475747092040982368961 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) = N3.frac (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625) (368230830278663610918021828785979434324374569469527075739149654627828282637103694305929967733757092582939740294362289431612760892478839823916625982367577391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (926029083631 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-173482544145 : Int) * (-173482544145 : Int) * (857529863730469592144161 : Int) = (30096193123021873781025 : Int) * 926029083631 * 926029083631 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) = N3.frac (30096193123021873781025) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082P08LogY ^ 2) = (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogY) := pow_two q11EdgeS005G010082P08LogY
  have hBridge39 : (q11EdgeS005G010082P08LogY ^ 2) = N3.frac (30096193123021873781025) (857529863730469592144161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 857529863730469592144161 - (30096193123021873781025 : Int) * 1) * (857529863730469592144161 : Int) = (827433670607447718363136 : Int) * 1 * 857529863730469592144161 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2)) = N3.frac (827433670607447718363136) (857529863730469592144161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (368230830278663610918021828785979434324374569469527075739149654627828282637103694305929967733757092582939740294362289431612760892478839823916625982367577391 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (857529863730469592144161 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (355307261490392646039362920778502729467528880538538682599271548706355177357896032329833424129573867958695540147975527187696525202020383367869333292623855616 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (827433670607447718363136 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625 : Int) * 857529863730469592144161 * (355307261490392646039362920778502729467528880538538682599271548706355177357896032329833424129573867958695540147975527187696525202020383367869333292623855616 : Int) = (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625 : Int) * 368230830278663610918021828785979434324374569469527075739149654627828282637103694305929967733757092582939740294362289431612760892478839823916625982367577391 * (827433670607447718363136 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))) = N3.frac (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625) (355307261490392646039362920778502729467528880538538682599271548706355177357896032329833424129573867958695540147975527187696525202020383367869333292623855616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (355307261490392646039362920778502729467528880538538682599271548706355177357896032329833424129573867958695540147975527187696525202020383367869333292623855616 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625 : Int) * (177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808 : Int) = (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625 : Int) * 1 * 355307261490392646039362920778502729467528880538538682599271548706355177357896032329833424129573867958695540147975527187696525202020383367869333292623855616 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2)))) = N3.frac (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625) (177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G010082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G010082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((752546539487 : Int) * 549755813888 - (376273269743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082P08LogUp - q11EdgeS005G010082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (752546539486 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (376273269743 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (752546539486 : Int) = (1 : Int) * 1099511627776 * (376273269743 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P08LogUp - q11EdgeS005G010082P08LogDown) / q11EdgeS005G010082P08LogDown) = N3.frac (1) (752546539486) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-12536677847507932261154685562919649382168858134706839456590109860884082740701631432893384554156225528534351757623480266502513275825080 : Int) * 177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808 - (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625 : Int) * 33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187) * (1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888 : Int) = (-740947813460033428335928314875502177279619096576849686778218376525518453905875956917065602799171243431443089964969554600830121770422034770007902710539564795 : Int) * 33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 * 177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) = N3.frac (-740947813460033428335928314875502177279619096576849686778218376525518453905875956917065602799171243431443089964969554600830121770422034770007902710539564795) (1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-740947813460033428335928314875502177279619096576849686778218376525518453905875956917065602799171243431443089964969554600830121770422034770007902710539564795 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888) * (931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 : Int) = (292584148635836357874652135247626463204936758568052009724869066672618984423532872580110409340833124853212561336290632346051653123944180696169971786712339394744538851657673 : Int) * 1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) + ((q11EdgeS005G010082P08LogK : Rat) * L2.lo)) = N3.frac (292584148635836357874652135247626463204936758568052009724869066672618984423532872580110409340833124853212561336290632346051653123944180696169971786712339394744538851657673) (931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (279169991171022793316642294897395001724486977565994679185141931126421925066918311116297690387522324824689352973409342790332984087301729789040190444204457984 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-12536677847507932261154685562919649382168858134706839456590109860884082740701631432893384554156225528534351757623480266502513275825080 : Int) * 177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808 + (128921447385857220840680355835868195940461613679163768110128747913559834204728522960428660707035819203692311922203548894707120802696133531494140625 : Int) * 33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187) * (279169991171022793316642294897395001724486977565994679185141931126421925066918311116297690387522324824689352973409342790332984087301729789040190444204457984 : Int) = (-105849687231965940835295636625790621270074112269527740833802211157526571401079943487576871095677243982379295354819813187478863726695053872956137859666924435 : Int) * 33064474055878454185832772031911109599122945519067743288426700303859461894900336273588792919783556052627805812617881066531549397941187 * 177653630745196323019681460389251364733764440269269341299635774353177588678948016164916712064786933979347770073987763593848262601010191683934666646311927808 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) = N3.frac (-105849687231965940835295636625790621270074112269527740833802211157526571401079943487576871095677243982379295354819813187478863726695053872956137859666924435) (279169991171022793316642294897395001724486977565994679185141931126421925066918311116297690387522324824689352973409342790332984087301729789040190444204457984) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (279169991171022793316642294897395001724486977565994679185141931126421925066918311116297690387522324824689352973409342790332984087301729789040190444204457984 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (752546539486 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-105849687231965940835295636625790621270074112269527740833802211157526571401079943487576871095677243982379295354819813187478863726695053872956137859666924435 : Int) * 752546539486 + (1 : Int) * 279169991171022793316642294897395001724486977565994679185141931126421925066918311116297690387522324824689352973409342790332984087301729789040190444204457984) * (1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888 : Int) = (-740947810621164816297731153527429232320880720805874899504499625269180789785191245072809432371921894178047767375951368320115566026054943194050845924705356037 : Int) * 279169991171022793316642294897395001724486977565994679185141931126421925066918311116297690387522324824689352973409342790332984087301729789040190444204457984 * 752546539486 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) + ((q11EdgeS005G010082P08LogUp - q11EdgeS005G010082P08LogDown) / q11EdgeS005G010082P08LogDown)) = N3.frac (-740947810621164816297731153527429232320880720805874899504499625269180789785191245072809432371921894178047767375951368320115566026054943194050845924705356037) (1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-740947810621164816297731153527429232320880720805874899504499625269180789785191245072809432371921894178047767375951368320115566026054943194050845924705356037 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888) * (931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 : Int) = (292584149989514399351927674305486887490803911657220821659240137581785142563229330138809599434215854112326543738010127430092953523333903985416238950201357294507303464384567 : Int) * 1954189938197159553216496064281765012071408842961962754295993517884953475468428177814083832712656273772825470813865399532330888611112108523281333109431205888 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) + ((q11EdgeS005G010082P08LogUp - q11EdgeS005G010082P08LogDown) / q11EdgeS005G010082P08LogDown)) + ((q11EdgeS005G010082P08LogK : Rat) * L2.hi)) = N3.frac (292584149989514399351927674305486887490803911657220821659240137581785142563229330138809599434215854112326543738010127430092953523333903985416238950201357294507303464384567) (931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (345234155877 : Int) * 931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 ≤ (292584148635836357874652135247626463204936758568052009724869066672618984423532872580110409340833124853212561336290632346051653123944180696169971786712339394744538851657673 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (292584148635836357874652135247626463204936758568052009724869066672618984423532872580110409340833124853212561336290632346051653123944180696169971786712339394744538851657673 : Int) * 1099511627776 < ((345234155877 : Int)+1) * 931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) + ((q11EdgeS005G010082P08LogK : Rat) * L2.lo))) = N3.frac (345234155877) 1099511627776 := root129_rdn_cert (345234155877 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((345234157476 : Int)-1) * 931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 < (292584149989514399351927674305486887490803911657220821659240137581785142563229330138809599434215854112326543738010127430092953523333903985416238950201357294507303464384567 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (292584149989514399351927674305486887490803911657220821659240137581785142563229330138809599434215854112326543738010127430092953523333903985416238950201357294507303464384567 : Int) * 1099511627776 ≤ (345234157476 : Int) * 931830376719074036224601776257402902637199803811055543087002524321057069524969185740510860782936226736462340743000697866597599320941976796761194758144000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) + ((q11EdgeS005G010082P08LogUp - q11EdgeS005G010082P08LogDown) / q11EdgeS005G010082P08LogDown)) + ((q11EdgeS005G010082P08LogK : Rat) * L2.hi))) = N3.frac (345234157476) 1099511627776 := root129_rup_cert (345234157476 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082P08LogPositive.lo = N3.frac (345234155877) (1099511627776) := by simp only [q11EdgeS005G010082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082P08LogPositive.hi = N3.frac (86308539369) (274877906944) := by simp only [q11EdgeS005G010082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (345234155877 : Int) * 1099511627776 = (345234155877 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) + ((q11EdgeS005G010082P08LogK : Rat) * L2.lo))) = q11EdgeS005G010082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (345234157476 : Int) * 274877906944 = (86308539369 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082P08LogY * q11EdgeS005G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P08LogY) * q11EdgeS005G010082P08LogP6) / ((1 : Rat) - (q11EdgeS005G010082P08LogY ^ 2))))) + ((q11EdgeS005G010082P08LogUp - q11EdgeS005G010082P08LogDown) / q11EdgeS005G010082P08LogDown)) + ((q11EdgeS005G010082P08LogK : Rat) * L2.hi))) = q11EdgeS005G010082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082P08LogValue : QI := ⟨((345234155877 : Rat) / 1099511627776), ((86308539369 : Rat) / 274877906944)⟩
theorem q11EdgeS005G010082P08LogValue_exact : logI q11EdgeS005G010082P08LogArgument = q11EdgeS005G010082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P08LogArgument q11EdgeS005G010082P08LogK q11EdgeS005G010082P08LogPositive q11EdgeS005G010082P08LogValue q11EdgeS005G010082P08LogK_exact q11EdgeS005G010082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P08LogArgument = N3.frac (177738237069146156601201982582064283884170961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (177738237069146156601201982582064283884170961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P08LogPositive.lo = N3.frac (345234155877) (1099511627776) := by simp only [q11EdgeS005G010082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P08LogPositive.hi = N3.frac (86308539369) (274877906944) := by simp only [q11EdgeS005G010082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P08LogValue.lo = N3.frac (345234155877) (1099511627776) := by simp only [q11EdgeS005G010082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P08LogValue.hi = N3.frac (86308539369) (274877906944) := by simp only [q11EdgeS005G010082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (345234155877 : Int) * 1099511627776 = (345234155877 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P08LogPositive.lo = q11EdgeS005G010082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (86308539369 : Int) * 274877906944 = (86308539369 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P08LogPositive.hi = q11EdgeS005G010082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P08AtanMagnitude : Rat := ((3172071008009876464969 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P08AtanReduced : Rat := ((3172071008009876464969 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P08AtanRatio : Rat := ((-260700584110494140124 : Rat) / 54968009472609876464969)
def q11EdgeS005G010082P08AtanDown : Rat := ((-81480155 : Rat) / 17179869184)
def q11EdgeS005G010082P08AtanUp : Rat := ((-5214729919 : Rat) / 1099511627776)
def q11EdgeS005G010082P08AtanIndex : Nat := 1
theorem q11EdgeS005G010082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P08AtanArgument = q11EdgeS005G010082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P08AtanArgument = N3.frac (-3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3172071008009876464969 : Int) * 1 < (0 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G010082P08AtanArgument) = N3.frac (3172071008009876464969) (12948984616150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3172071008009876464969) (12948984616150000000000))
  have hBridge8 : q11EdgeS005G010082P08AtanMagnitude = N3.frac (3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3172071008009876464969 : Int) * 12948984616150000000000 = (3172071008009876464969 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G010082P08AtanArgument) = q11EdgeS005G010082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G010082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P08AtanMagnitude = q11EdgeS005G010082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P08AtanMagnitude = N3.frac (3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3172071008009876464969 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P08AtanReduced = N3.frac (3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3172071008009876464969 : Int) * 12948984616150000000000 = (3172071008009876464969 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P08AtanMagnitude = q11EdgeS005G010082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P08AtanIndex_exact : atIdx q11EdgeS005G010082P08AtanReduced = q11EdgeS005G010082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P08AtanReduced = N3.frac (3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 12948984616150000000000 ≤ (3172071008009876464969 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (3172071008009876464969 : Int) * 8 < (3 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G010082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G010082P08AtanIndex]
theorem q11EdgeS005G010082P08AtanRatio_exact : (q11EdgeS005G010082P08AtanReduced - (q11EdgeS005G010082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P08AtanReduced * ((q11EdgeS005G010082P08AtanIndex : Rat) / 4)) = q11EdgeS005G010082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P08AtanReduced = N3.frac (3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G010082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G010082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3172071008009876464969 : Int) * 4 - (1 : Int) * 12948984616150000000000) * (12948984616150000000000 : Int) = (-65175146027623535031 : Int) * 12948984616150000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P08AtanReduced - ((q11EdgeS005G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-65175146027623535031) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3172071008009876464969 : Int) * (1 : Int) * (51795938464600000000000 : Int) = (3172071008009876464969 : Int) * 12948984616150000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P08AtanReduced * ((q11EdgeS005G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3172071008009876464969) (51795938464600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 51795938464600000000000 + (3172071008009876464969 : Int) * 1) * (51795938464600000000000 : Int) = (54968009472609876464969 : Int) * 1 * 51795938464600000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P08AtanReduced * ((q11EdgeS005G010082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (54968009472609876464969) (51795938464600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54968009472609876464969 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54968009472609876464969 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-65175146027623535031 : Int) * 51795938464600000000000 * (54968009472609876464969 : Int) = (-260700584110494140124 : Int) * 12948984616150000000000 * (54968009472609876464969 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P08AtanReduced - ((q11EdgeS005G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P08AtanReduced * ((q11EdgeS005G010082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-260700584110494140124) (54968009472609876464969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P08AtanRatio = N3.frac (-260700584110494140124) (54968009472609876464969) := by simp only [q11EdgeS005G010082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (54968009472609876464969 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (54968009472609876464969 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-260700584110494140124 : Int) * 54968009472609876464969 = (-260700584110494140124 : Int) * 54968009472609876464969 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P08AtanReduced - ((q11EdgeS005G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P08AtanReduced * ((q11EdgeS005G010082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P08AtanDown_exact : rdn q11EdgeS005G010082P08AtanRatio = q11EdgeS005G010082P08AtanDown := by
  have hBridge1 : q11EdgeS005G010082P08AtanRatio = N3.frac (-260700584110494140124) (54968009472609876464969) := by simp only [q11EdgeS005G010082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (54968009472609876464969 : Nat) := by decide +kernel
  have hInt3 : (-5214729920 : Int) * 54968009472609876464969 ≤ (-260700584110494140124 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-260700584110494140124 : Int) * 1099511627776 < ((-5214729920 : Int)+1) * 54968009472609876464969 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P08AtanRatio) = N3.frac (-5214729920) 1099511627776 := root129_rdn_cert (-5214729920 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-5214729920 : Int) * 17179869184 = (-81480155 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P08AtanRatio) = q11EdgeS005G010082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P08AtanUp_exact : rup q11EdgeS005G010082P08AtanRatio = q11EdgeS005G010082P08AtanUp := by
  have hBridge1 : q11EdgeS005G010082P08AtanRatio = N3.frac (-260700584110494140124) (54968009472609876464969) := by simp only [q11EdgeS005G010082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (54968009472609876464969 : Nat) := by decide +kernel
  have hInt3 : ((-5214729919 : Int)-1) * 54968009472609876464969 < (-260700584110494140124 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-260700584110494140124 : Int) * 1099511627776 ≤ (-5214729919 : Int) * 54968009472609876464969 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P08AtanRatio) = N3.frac (-5214729919) 1099511627776 := root129_rup_cert (-5214729919 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P08AtanUp = N3.frac (-5214729919) (1099511627776) := by simp only [q11EdgeS005G010082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-5214729919 : Int) * 1099511627776 = (-5214729919 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P08AtanRatio) = q11EdgeS005G010082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P08AtanH0 : Rat := ((1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993 : Rat) / (693 * 2 ^ 340))
def q11EdgeS005G010082P08AtanH1 : Rat := ((1752931475163011408605224554990211552791590359503475119641123234830919442563560617311 : Rat) / (693 * 2 ^ 272))
def q11EdgeS005G010082P08AtanH2 : Rat := ((17817442761536057070356020229471795067890600004921526356233047213 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS005G010082P08AtanH3 : Rat := ((8623965429170645817795680816146177137519439 : Rat) / (693 * 2 ^ 136))
def q11EdgeS005G010082P08AtanH4 : Rat := ((3246567205831951668191 : Rat) / (99 * 2 ^ 68))
def q11EdgeS005G010082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P08AtanP1 : Rat := ((6639015658824025 : Rat) / (1 * 2 ^ 68))
def q11EdgeS005G010082P08AtanP2 : Rat := ((44076528918110602719845917200625 : Rat) / (1 * 2 ^ 136))
def q11EdgeS005G010082P08AtanP3 : Rat := ((292624765673946252974620521048541934307495015625 : Rat) / (1 * 2 ^ 204))
def q11EdgeS005G010082P08AtanP4 : Rat := ((1942740401469040218683408276956800154794091562909063236500390625 : Rat) / (1 * 2 ^ 272))
def q11EdgeS005G010082P08AtanP5 : Rat := ((12897883946383030873391417561723592322674124899593164157364391315948640634765625 : Rat) / (1 * 2 ^ 340))
def q11EdgeS005G010082P08AtanP6 : Rat := ((85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS005G010082P08AtanH6_exact : hsum (-q11EdgeS005G010082P08AtanDown ^ 2) 6 0 = q11EdgeS005G010082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge8 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (-6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P08AtanH5_exact : hsum (-q11EdgeS005G010082P08AtanDown ^ 2) 5 1 = q11EdgeS005G010082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge8 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (-6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6639015658824025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH6)) = q11EdgeS005G010082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P08AtanDown ^ 2) 5 0 q11EdgeS005G010082P08AtanH6 q11EdgeS005G010082P08AtanH5 q11EdgeS005G010082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f715a63d5b5afdc : q11EdgeS005G010082P08AtanH4 = N3.frac (3246567205831951668191) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanH4_exact : hsum (-q11EdgeS005G010082P08AtanDown ^ 2) 4 2 = q11EdgeS005G010082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge8 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (-6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P08AtanH4 = N3.frac (3246567205831951668191) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_3f715a63d5b5afdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6639015658824025 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-6639015658824025 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH5) = N3.frac (-6639015658824025) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-6639015658824025 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246567205831951668191 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH5)) = N3.frac (3246567205831951668191) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246567205831951668191 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246567205831951668191 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH5)) = q11EdgeS005G010082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P08AtanDown ^ 2) 4 1 q11EdgeS005G010082P08AtanH5 q11EdgeS005G010082P08AtanH4 q11EdgeS005G010082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_84026026b331795d : q11EdgeS005G010082P08AtanH3 = N3.frac (8623965429170645817795680816146177137519439) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanH3_exact : hsum (-q11EdgeS005G010082P08AtanDown ^ 2) 3 3 = q11EdgeS005G010082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge8 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (-6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P08AtanH3 = N3.frac (8623965429170645817795680816146177137519439) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_84026026b331795d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P08AtanH4 = N3.frac (3246567205831951668191) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_3f715a63d5b5afdc
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6639015658824025 : Int) * (3246567205831951668191 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-21554010516942888583604943508059088775 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH4) = N3.frac (-21554010516942888583604943508059088775) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-21554010516942888583604943508059088775 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8623965429170645817795680816146177137519439 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH4)) = N3.frac (8623965429170645817795680816146177137519439) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8623965429170645817795680816146177137519439 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8623965429170645817795680816146177137519439 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH4)) = q11EdgeS005G010082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P08AtanDown ^ 2) 3 2 q11EdgeS005G010082P08AtanH4 q11EdgeS005G010082P08AtanH3 q11EdgeS005G010082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9d09f74b823c4cf : q11EdgeS005G010082P08AtanH2 = N3.frac (17817442761536057070356020229471795067890600004921526356233047213) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanH2_exact : hsum (-q11EdgeS005G010082P08AtanDown ^ 2) 2 4 = q11EdgeS005G010082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge8 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (-6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P08AtanH2 = N3.frac (17817442761536057070356020229471795067890600004921526356233047213) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_c9d09f74b823c4cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P08AtanH3 = N3.frac (8623965429170645817795680816146177137519439) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_84026026b331795d
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6639015658824025 : Int) * (8623965429170645817795680816146177137519439 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-57254641525420970651090081403173775117358028416120317721975 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH3) = N3.frac (-57254641525420970651090081403173775117358028416120317721975) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-57254641525420970651090081403173775117358028416120317721975 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17817442761536057070356020229471795067890600004921526356233047213 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH3)) = N3.frac (17817442761536057070356020229471795067890600004921526356233047213) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17817442761536057070356020229471795067890600004921526356233047213 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17817442761536057070356020229471795067890600004921526356233047213 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH3)) = q11EdgeS005G010082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P08AtanDown ^ 2) 2 3 q11EdgeS005G010082P08AtanH3 q11EdgeS005G010082P08AtanH2 q11EdgeS005G010082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00380d1ec41f6246 : q11EdgeS005G010082P08AtanH1 = N3.frac (1752931475163011408605224554990211552791590359503475119641123234830919442563560617311) (((693 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanH1_exact : hsum (-q11EdgeS005G010082P08AtanDown ^ 2) 1 5 = q11EdgeS005G010082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge8 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (-6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P08AtanH1 = N3.frac (1752931475163011408605224554990211552791590359503475119641123234830919442563560617311) (((693 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_00380d1ec41f6246
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P08AtanH2 = N3.frac (17817442761536057070356020229471795067890600004921526356233047213) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_c9d09f74b823c4cf
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6639015658824025 : Int) * (17817442761536057070356020229471795067890600004921526356233047213 : Int) * (((693 * 2 ^ 272 : Nat) : Int) : Int) = (-23658056298807732258649995073085624018936672478901488441869269419971039576738465 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH2) = N3.frac (-23658056298807732258649995073085624018936672478901488441869269419971039576738465) (((693 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 272 : Nat) : Int) + (-23658056298807732258649995073085624018936672478901488441869269419971039576738465 : Int) * 3) * (((693 * 2 ^ 272 : Nat) : Int) : Int) = (1752931475163011408605224554990211552791590359503475119641123234830919442563560617311 : Int) * 3 * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH2)) = N3.frac (1752931475163011408605224554990211552791590359503475119641123234830919442563560617311) (((693 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1752931475163011408605224554990211552791590359503475119641123234830919442563560617311 : Int) * ((693 * 2 ^ 272 : Nat) : Int) = (1752931475163011408605224554990211552791590359503475119641123234830919442563560617311 : Int) * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH2)) = q11EdgeS005G010082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P08AtanDown ^ 2) 1 4 q11EdgeS005G010082P08AtanH2 q11EdgeS005G010082P08AtanH1 q11EdgeS005G010082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5d32637b9660bf6 : q11EdgeS005G010082P08AtanH0 = N3.frac (1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993) (((693 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanH0_exact : hsum (-q11EdgeS005G010082P08AtanDown ^ 2) 0 6 = q11EdgeS005G010082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge8 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (-6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P08AtanH0 = N3.frac (1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993) (((693 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_c5d32637b9660bf6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P08AtanH1 = N3.frac (1752931475163011408605224554990211552791590359503475119641123234830919442563560617311) (((693 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_00380d1ec41f6246
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6639015658824025 : Int) * (1752931475163011408605224554990211552791590359503475119641123234830919442563560617311 : Int) * (((693 * 2 ^ 340 : Nat) : Int) : Int) = (-11637739512452730202983922237162016699641671082254510670700691582212361735297658992218312893317696775 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH1) = N3.frac (-11637739512452730202983922237162016699641671082254510670700691582212361735297658992218312893317696775) (((693 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 340 : Nat) : Int) + (-11637739512452730202983922237162016699641671082254510670700691582212361735297658992218312893317696775 : Int) * 1) * (((693 * 2 ^ 340 : Nat) : Int) : Int) = (1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993 : Int) * 1 * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH1)) = N3.frac (1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993) (((693 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993 : Int) * ((693 * 2 ^ 340 : Nat) : Int) = (1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993 : Int) * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P08AtanDown ^ 2)) * q11EdgeS005G010082P08AtanH1)) = q11EdgeS005G010082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P08AtanDown ^ 2) 0 5 q11EdgeS005G010082P08AtanH1 q11EdgeS005G010082P08AtanH0 q11EdgeS005G010082P08AtanH1_exact hBridge33
theorem q11EdgeS005G010082P08AtanP0_exact : (q11EdgeS005G010082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_feadc5d7fdb21b8b : q11EdgeS005G010082P08AtanP1 = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanP1_exact : (q11EdgeS005G010082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P08AtanP1 = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_feadc5d7fdb21b8b
  have hBridge2 : q11EdgeS005G010082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge10 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6639015658824025 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P08AtanP0 * (q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6639015658824025 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (6639015658824025 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P08AtanP0 * (q11EdgeS005G010082P08AtanDown ^ 2)) = q11EdgeS005G010082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08AtanDown ^ 2) 0 q11EdgeS005G010082P08AtanP0 q11EdgeS005G010082P08AtanP1 q11EdgeS005G010082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a9a0b02ec49a539 : q11EdgeS005G010082P08AtanP2 = N3.frac (44076528918110602719845917200625) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanP2_exact : (q11EdgeS005G010082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P08AtanP2 = N3.frac (44076528918110602719845917200625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_9a9a0b02ec49a539
  have hBridge2 : q11EdgeS005G010082P08AtanP1 = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_feadc5d7fdb21b8b
  have hBridge3 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge10 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6639015658824025 : Int) * (6639015658824025 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (44076528918110602719845917200625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P08AtanP1 * (q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (44076528918110602719845917200625) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44076528918110602719845917200625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (44076528918110602719845917200625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P08AtanP1 * (q11EdgeS005G010082P08AtanDown ^ 2)) = q11EdgeS005G010082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08AtanDown ^ 2) 1 q11EdgeS005G010082P08AtanP1 q11EdgeS005G010082P08AtanP2 q11EdgeS005G010082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c9d59d38d045c114 : q11EdgeS005G010082P08AtanP3 = N3.frac (292624765673946252974620521048541934307495015625) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanP3_exact : (q11EdgeS005G010082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P08AtanP3 = N3.frac (292624765673946252974620521048541934307495015625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_c9d59d38d045c114
  have hBridge2 : q11EdgeS005G010082P08AtanP2 = N3.frac (44076528918110602719845917200625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_9a9a0b02ec49a539
  have hBridge3 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge10 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44076528918110602719845917200625 : Int) * (6639015658824025 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (292624765673946252974620521048541934307495015625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P08AtanP2 * (q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (292624765673946252974620521048541934307495015625) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292624765673946252974620521048541934307495015625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (292624765673946252974620521048541934307495015625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P08AtanP2 * (q11EdgeS005G010082P08AtanDown ^ 2)) = q11EdgeS005G010082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08AtanDown ^ 2) 2 q11EdgeS005G010082P08AtanP2 q11EdgeS005G010082P08AtanP3 q11EdgeS005G010082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_78161d4470c3028d : q11EdgeS005G010082P08AtanP4 = N3.frac (1942740401469040218683408276956800154794091562909063236500390625) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanP4_exact : (q11EdgeS005G010082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P08AtanP4 = N3.frac (1942740401469040218683408276956800154794091562909063236500390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_78161d4470c3028d
  have hBridge2 : q11EdgeS005G010082P08AtanP3 = N3.frac (292624765673946252974620521048541934307495015625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_c9d59d38d045c114
  have hBridge3 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge10 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292624765673946252974620521048541934307495015625 : Int) * (6639015658824025 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (1942740401469040218683408276956800154794091562909063236500390625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P08AtanP3 * (q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (1942740401469040218683408276956800154794091562909063236500390625) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1942740401469040218683408276956800154794091562909063236500390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (1942740401469040218683408276956800154794091562909063236500390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P08AtanP3 * (q11EdgeS005G010082P08AtanDown ^ 2)) = q11EdgeS005G010082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08AtanDown ^ 2) 3 q11EdgeS005G010082P08AtanP3 q11EdgeS005G010082P08AtanP4 q11EdgeS005G010082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1cd2a8869278a820 : q11EdgeS005G010082P08AtanP5 = N3.frac (12897883946383030873391417561723592322674124899593164157364391315948640634765625) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanP5_exact : (q11EdgeS005G010082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P08AtanP5 = N3.frac (12897883946383030873391417561723592322674124899593164157364391315948640634765625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_1cd2a8869278a820
  have hBridge2 : q11EdgeS005G010082P08AtanP4 = N3.frac (1942740401469040218683408276956800154794091562909063236500390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_78161d4470c3028d
  have hBridge3 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge10 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1942740401469040218683408276956800154794091562909063236500390625 : Int) * (6639015658824025 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (12897883946383030873391417561723592322674124899593164157364391315948640634765625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P08AtanP4 * (q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (12897883946383030873391417561723592322674124899593164157364391315948640634765625) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12897883946383030873391417561723592322674124899593164157364391315948640634765625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (12897883946383030873391417561723592322674124899593164157364391315948640634765625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P08AtanP4 * (q11EdgeS005G010082P08AtanDown ^ 2)) = q11EdgeS005G010082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08AtanDown ^ 2) 4 q11EdgeS005G010082P08AtanP4 q11EdgeS005G010082P08AtanP5 q11EdgeS005G010082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_57fea726c500c749 : q11EdgeS005G010082P08AtanP6 = N3.frac (85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanP6_exact : (q11EdgeS005G010082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P08AtanP6 = N3.frac (85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_57fea726c500c749
  have hBridge2 : q11EdgeS005G010082P08AtanP5 = N3.frac (12897883946383030873391417561723592322674124899593164157364391315948640634765625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_1cd2a8869278a820
  have hBridge3 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81480155 : Int) * (-81480155 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (6639015658824025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P08AtanDown ^ 2) = (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanDown) := pow_two q11EdgeS005G010082P08AtanDown
  have hBridge10 : (q11EdgeS005G010082P08AtanDown ^ 2) = N3.frac (6639015658824025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12897883946383030873391417561723592322674124899593164157364391315948640634765625 : Int) * (6639015658824025 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P08AtanP5 * (q11EdgeS005G010082P08AtanDown ^ 2)) = N3.frac (85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P08AtanP5 * (q11EdgeS005G010082P08AtanDown ^ 2)) = q11EdgeS005G010082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P08AtanDown ^ 2) 5 q11EdgeS005G010082P08AtanP5 q11EdgeS005G010082P08AtanP6 q11EdgeS005G010082P08AtanP5_exact hBridge19
def q11EdgeS005G010082P08AtanSeries : QI := ⟨((-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495 : Rat) / (9009 * 2 ^ 442)), ((-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209 : Rat) / (9009 * 2 ^ 442))⟩
def q11EdgeS005G010082P08AtanShifted : QI := ⟨((11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Rat) / (4295825958251953125 * 2 ^ 442)), ((11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS005G010082P08AtanPositive : QI := ⟨((11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Rat) / (4295825958251953125 * 2 ^ 442)), ((11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS005G010082P08AtanValue : QI := ⟨((-132071098923 : Rat) / 549755813888), ((-66035549461 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fe6e8c1d050c6168 : q11EdgeS005G010082P08AtanSeries.lo = N3.frac (-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495) (((9009 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9da85c43a130d1c : q11EdgeS005G010082P08AtanSeries.hi = N3.frac (-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209) (((9009 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanSeries_exact : atser q11EdgeS005G010082P08AtanRatio = q11EdgeS005G010082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P08AtanRatio q11EdgeS005G010082P08AtanDown q11EdgeS005G010082P08AtanUp q11EdgeS005G010082P08AtanH0 q11EdgeS005G010082P08AtanP6 q11EdgeS005G010082P08AtanSeries
    q11EdgeS005G010082P08AtanDown_exact q11EdgeS005G010082P08AtanUp_exact q11EdgeS005G010082P08AtanH0_exact q11EdgeS005G010082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P08AtanDown = N3.frac (-81480155) (17179869184) := by simp only [q11EdgeS005G010082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P08AtanUp = N3.frac (-5214729919) (1099511627776) := by simp only [q11EdgeS005G010082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P08AtanH0 = N3.frac (1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993) (((693 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_c5d32637b9660bf6
  have hBridge7 : q11EdgeS005G010082P08AtanP6 = N3.frac (85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_57fea726c500c749
  have hInt8 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-81480155 : Int) * 1 < (0 : Int) * 17179869184 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-81480155 : Int) * (1552131468589705865186104516511694722721600687912529873175021746276325554366116237489955884524330413535993 : Int) * (((693 * 2 ^ 374 : Nat) : Int) : Int) = (-126467912641066865299772899851572945320038045899219560508431114014965679000212077778698416414204543366126807718915 : Int) * 17179869184 * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanH0) = N3.frac (-126467912641066865299772899851572945320038045899219560508431114014965679000212077778698416414204543366126807718915) (((693 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G010082P08AtanDown) = N3.frac (81480155) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-81480155) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (81480155 : Int) * (85629253485731953252861313770545473754541386803538240440893827052994442852148622134218994140625 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (6977084846551729839495894039527679636068464150667250379551297366821180417731711814532594446522216796875 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G010082P08AtanDown) * q11EdgeS005G010082P08AtanP6) = N3.frac (6977084846551729839495894039527679636068464150667250379551297366821180417731711814532594446522216796875) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6977084846551729839495894039527679636068464150667250379551297366821180417731711814532594446522216796875 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (6977084846551729839495894039527679636068464150667250379551297366821180417731711814532594446522216796875 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G010082P08AtanDown) * q11EdgeS005G010082P08AtanP6) / (13 : Rat)) = N3.frac (6977084846551729839495894039527679636068464150667250379551297366821180417731711814532594446522216796875) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-126467912641066865299772899851572945320038045899219560508431114014965679000212077778698416414204543366126807718915 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (6977084846551729839495894039527679636068464150667250379551297366821180417731711814532594446522216796875 : Int) * ((693 * 2 ^ 374 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495 : Int) * ((693 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanH0) - (((-q11EdgeS005G010082P08AtanDown) * q11EdgeS005G010082P08AtanP6) / (13 : Rat))) = N3.frac (-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-126467912641066865299772899851572945320038045899219560508431114014965679000212077778698416414204543366126807718915 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (6977084846551729839495894039527679636068464150667250379551297366821180417731711814532594446522216796875 : Int) * ((693 * 2 ^ 374 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (-485247613349411637015593313605835951022448619423715092713646023718844424145260621790053365581744720789670994730427834770843965459226745 : Int) * ((693 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanH0) + (((-q11EdgeS005G010082P08AtanDown) * q11EdgeS005G010082P08AtanP6) / (13 : Rat))) = N3.frac (-485247613349411637015593313605835951022448619423715092713646023718844424145260621790053365581744720789670994730427834770843965459226745) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5214729919 : Int) * 17179869184 - (-81480155 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge44 : (q11EdgeS005G010082P08AtanUp - q11EdgeS005G010082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-485247613349411637015593313605835951022448619423715092713646023718844424145260621790053365581744720789670994730427834770843965459226745 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 442 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanH0) + (((-q11EdgeS005G010082P08AtanDown) * q11EdgeS005G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P08AtanUp - q11EdgeS005G010082P08AtanDown)) = N3.frac (-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G010082P08AtanSeries.lo = N3.frac (-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fe6e8c1d050c6168
  have hBridge53 : q11EdgeS005G010082P08AtanSeries.hi = N3.frac (-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c9da85c43a130d1c
  have hInt54 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) = (-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanH0) - (((-q11EdgeS005G010082P08AtanDown) * q11EdgeS005G010082P08AtanP6) / (13 : Rat))) = q11EdgeS005G010082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) = (-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G010082P08AtanDown * q11EdgeS005G010082P08AtanH0) + (((-q11EdgeS005G010082P08AtanDown) * q11EdgeS005G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P08AtanUp - q11EdgeS005G010082P08AtanDown)) = q11EdgeS005G010082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_73634be046b0b6c1 : q11EdgeS005G010082P08AtanShifted.lo = N3.frac (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0203de776862a4bd : q11EdgeS005G010082P08AtanShifted.hi = N3.frac (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanShifted_exact : atanS q11EdgeS005G010082P08AtanReduced = q11EdgeS005G010082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P08AtanReduced q11EdgeS005G010082P08AtanRatio q11EdgeS005G010082P08AtanIndex q11EdgeS005G010082P08AtanSeries q11EdgeS005G010082P08AtanShifted
    q11EdgeS005G010082P08AtanIndex_exact q11EdgeS005G010082P08AtanRatio_exact q11EdgeS005G010082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P08AtanSeries.lo = N3.frac (-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fe6e8c1d050c6168
  have hBridge9 : q11EdgeS005G010082P08AtanSeries.hi = N3.frac (-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c9da85c43a130d1c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) + (-485247613349411637015593313615506190619769316981256401852431387694435315458085430816111463732158876848647147305370010673723757939695495 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G010082P08AtanSeries.lo) = N3.frac (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) + (-485247613256357680408853475668995247740148083520369814763252125210478783572961844083054476292070820838867947836803628065634036787929209 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G010082P08AtanSeries.hi) = N3.frac (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082P08AtanShifted.lo = N3.frac (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_73634be046b0b6c1
  have hBridge21 : q11EdgeS005G010082P08AtanShifted.hi = N3.frac (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_0203de776862a4bd
  have hInt22 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G010082P08AtanSeries.lo) = q11EdgeS005G010082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G010082P08AtanSeries.hi) = q11EdgeS005G010082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ff0d3fb3ebfe3436 : q11EdgeS005G010082P08AtanPositive.lo = N3.frac (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2112f5a85b56c582 : q11EdgeS005G010082P08AtanPositive.hi = N3.frac (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P08AtanPositive_exact : atanP q11EdgeS005G010082P08AtanMagnitude = q11EdgeS005G010082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P08AtanMagnitude q11EdgeS005G010082P08AtanReduced q11EdgeS005G010082P08AtanShifted q11EdgeS005G010082P08AtanPositive
    q11EdgeS005G010082P08AtanReduced_exact q11EdgeS005G010082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P08AtanMagnitude = N3.frac (3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3172071008009876464969 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P08AtanShifted.lo = N3.frac (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_73634be046b0b6c1
  have hBridge10 : q11EdgeS005G010082P08AtanShifted.hi = N3.frac (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_0203de776862a4bd
  have hBridge11 : q11EdgeS005G010082P08AtanPositive.lo = N3.frac (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ff0d3fb3ebfe3436
  have hBridge12 : q11EdgeS005G010082P08AtanPositive.hi = N3.frac (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2112f5a85b56c582
  have hInt13 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P08AtanShifted.lo = q11EdgeS005G010082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P08AtanShifted.hi = q11EdgeS005G010082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P08AtanValue_exact : atanI q11EdgeS005G010082P08AtanArgument = q11EdgeS005G010082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P08AtanArgument q11EdgeS005G010082P08AtanMagnitude q11EdgeS005G010082P08AtanPositive q11EdgeS005G010082P08AtanValue
    q11EdgeS005G010082P08AtanMagnitude_exact q11EdgeS005G010082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P08AtanArgument = N3.frac (-3172071008009876464969) (12948984616150000000000) := by simp only [q11EdgeS005G010082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3172071008009876464969 : Int) * 1 < (0 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P08AtanPositive.lo = N3.frac (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ff0d3fb3ebfe3436
  have hBridge10 : q11EdgeS005G010082P08AtanPositive.hi = N3.frac (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2112f5a85b56c582
  have hBridge11 : (-q11EdgeS005G010082P08AtanPositive.hi) = N3.frac (-11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-264142197846 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) ≤ (-11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35094982810960289207121355770247785786029787213117768758359152354388828287933625796332729225290779801044171987915813399019588679235392288693067257479168 rfl
  have hInt14 : (-11720407779838387833538003064546478856585550889749272932112036155390673424330751853721752004324935372586772819686449616363691958754700934889199386553907 : Int) * 1099511627776 < ((-264142197846 : Int)+1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13692089990474126945108982872222997581663301872938347502794852609980553278513407871571820432115848048720276097145289684197653875132607711306932742520831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G010082P08AtanPositive.hi)) = N3.frac (-264142197846) 1099511627776 := root129_rdn_cert (-264142197846 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G010082P08AtanPositive.lo) = N3.frac (-11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-264142197844 : Int)-1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) < (-11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35094982918244196872854089010741792174427535313141460688384430647771407991778301174334319663308083283878224551335980223379147798136037784659818975330303 rfl
  have hInt19 : (-11720407779794016249212514186036071160679586252111964637981983657140685800856751459677290114093915820779747900312543656554928385674289781617357186601421 : Int) * 1099511627776 ≤ (-264142197844 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13692089883190219279376249631728991193265553772914655572769574316597973574668732493570229994098544565886223533725122859838094756231962215340181024669696 rfl
  have hBridge20 : (rup (-q11EdgeS005G010082P08AtanPositive.lo)) = N3.frac (-264142197844) 1099511627776 := root129_rup_cert (-264142197844 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G010082P08AtanValue.lo = N3.frac (-132071098923) (549755813888) := by simp only [q11EdgeS005G010082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G010082P08AtanValue.hi = N3.frac (-66035549461) (274877906944) := by simp only [q11EdgeS005G010082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-264142197846 : Int) * 549755813888 = (-132071098923 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G010082P08AtanPositive.hi)) = q11EdgeS005G010082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-264142197844 : Int) * 274877906944 = (-66035549461 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G010082P08AtanPositive.lo)) = q11EdgeS005G010082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G010082P08 : EV := ⟨⟨((-329231701 : Rat) / 8589934592), ((-42141657503 : Rat) / 1099511627776)⟩, ⟨((345234155877 : Rat) / 2199023255552), ((86308539369 : Rat) / 549755813888)⟩, ⟨((-132071098923 : Rat) / 549755813888), ((-66035549461 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G010082P08AtU_exact : edge q11EdgeS005G010082P08U q11EdgeS005G010082Y = q11EdgeS005G010082P08 := by
  refine q11Edge082_exact q11EdgeS005G010082P08U q11EdgeS005G010082Y q11EdgeS005G010082P08LogArgument q11EdgeS005G010082P08AtanArgument q11EdgeS005G010082P08LogValue q11EdgeS005G010082P08AtanValue q11EdgeS005G010082P08
    q11EdgeS005G010082P08LogArgument_exact q11EdgeS005G010082P08AtanArgument_exact q11EdgeS005G010082P08LogValue_exact q11EdgeS005G010082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P08U = N3.frac (-3172071008009876464969) (11394851455513409845000) := by simp only [q11EdgeS005G010082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-3172071008009876464969 : Int) * 1 < (0 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G010082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P08LogValue.lo = N3.frac (345234155877) (1099511627776) := by simp only [q11EdgeS005G010082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P08LogValue.hi = N3.frac (86308539369) (274877906944) := by simp only [q11EdgeS005G010082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (345234155877 : Int) * (2199023255552 : Int) = (345234155877 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.lo) = N3.frac (345234155877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (86308539369 : Int) * (549755813888 : Int) = (86308539369 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.hi) = N3.frac (86308539369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P08AtanValue.lo = N3.frac (-132071098923) (549755813888) := by simp only [q11EdgeS005G010082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P08AtanValue.hi = N3.frac (-66035549461) (274877906944) := by simp only [q11EdgeS005G010082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((86308539369 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-463447274519 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.hi) - (1 : Rat)) = N3.frac (-463447274519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3172071008009876464969 : Int) * (-463447274519 : Int) * (6264385836058636054236086927360000 : Int) = (1470087663242914265923765429824911 : Int) * 11394851455513409845000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.hi) - (1 : Rat))) = N3.frac (1470087663242914265923765429824911) (6264385836058636054236086927360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (-132071098923 : Int) * (9788102868841618834743885824 : Int) = (-2672166606549924739697578125 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P08AtanValue.lo) = N3.frac (-2672166606549924739697578125) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (481875833542972004172006686720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1470087663242914265923765429824911 : Int) * 9788102868841618834743885824 + (-2672166606549924739697578125 : Int) * 6264385836058636054236086927360000) * (481875833542972004172006686720000 : Int) = (-18469151149925966729437274628853 : Int) * 6264385836058636054236086927360000 * 9788102868841618834743885824 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P08AtanValue.lo)) = N3.frac (-18469151149925966729437274628853) (481875833542972004172006686720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((345234155877 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1853789099675 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1853789099675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1002301733769381768677773908377600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3172071008009876464969 : Int) * (-1853789099675 : Int) * (1002301733769381768677773908377600 : Int) = (235214026321751944220114167471403 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.lo) - (1 : Rat))) = N3.frac (235214026321751944220114167471403) (1002301733769381768677773908377600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (-66035549461 : Int) * (4894051434420809417371942912 : Int) = (-1336083303264845975617421875 : Int) * 2278970291102681969 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P08AtanValue.hi) = N3.frac (-1336083303264845975617421875) (4894051434420809417371942912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1002301733769381768677773908377600 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1002301733769381768677773908377600 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((235214026321751944220114167471403 : Int) * 4894051434420809417371942912 + (-1336083303264845975617421875 : Int) * 1002301733769381768677773908377600) * (1002301733769381768677773908377600 : Int) = (-38415834186888511586333832528597 : Int) * 1002301733769381768677773908377600 * 4894051434420809417371942912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P08AtanValue.hi)) = N3.frac (-38415834186888511586333832528597) (1002301733769381768677773908377600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (481875833542972004172006686720000 : Nat) := by decide +kernel
  have hInt79 : (-42141657728 : Int) * 481875833542972004172006686720000 ≤ (-18469151149925966729437274628853 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-18469151149925966729437274628853 : Int) * 1099511627776 < ((-42141657728 : Int)+1) * 481875833542972004172006686720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P08AtanValue.lo))) = N3.frac (-42141657728) 1099511627776 := root129_rdn_cert (-42141657728 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1002301733769381768677773908377600 : Nat) := by decide +kernel
  have hInt83 : ((-42141657503 : Int)-1) * 1002301733769381768677773908377600 < (-38415834186888511586333832528597 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-38415834186888511586333832528597 : Int) * 1099511627776 ≤ (-42141657503 : Int) * 1002301733769381768677773908377600 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P08AtanValue.hi))) = N3.frac (-42141657503) 1099511627776 := root129_rup_cert (-42141657503 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P08.g.lo = N3.frac (-329231701) (8589934592) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-42141657728 : Int) * 8589934592 = (-329231701 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P08AtanValue.lo))) = q11EdgeS005G010082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P08.g.hi = N3.frac (-42141657503) (1099511627776) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-42141657503 : Int) * 1099511627776 = (-42141657503 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P08AtanValue.hi))) = q11EdgeS005G010082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P08.l.lo = N3.frac (345234155877) (2199023255552) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (345234155877 : Int) * 2199023255552 = (345234155877 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.lo) = q11EdgeS005G010082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P08.l.hi = N3.frac (86308539369) (549755813888) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (86308539369 : Int) * 549755813888 = (86308539369 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P08LogValue.hi) = q11EdgeS005G010082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P08.a.lo = N3.frac (-132071098923) (549755813888) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-132071098923 : Int) * 549755813888 = (-132071098923 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P08AtanValue.lo = q11EdgeS005G010082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P08.a.hi = N3.frac (-66035549461) (274877906944) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-66035549461 : Int) * 274877906944 = (-66035549461 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P08AtanValue.hi = q11EdgeS005G010082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P08_exact : edge (q11EdgeS005G010082X - pinnedEdge 8) q11EdgeS005G010082Y = q11EdgeS005G010082P08 := by
  rw [q11EdgeS005G010082P08U_exact]
  exact q11EdgeS005G010082P08AtU_exact

end Li2Lean.P0.Q11Data
end
