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

def q11EdgeS005G010082P06U : Rat := ((-323358144131524003719 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082P06LogArgument : Rat := ((167780763078665546292307848438626275525830961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082P06AtanArgument : Rat := ((-323358144131524003719 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082P06U_exact : q11EdgeS005G010082X - pinnedEdge 6 = q11EdgeS005G010082P06U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (32 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (-323358144131524003719 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 6) = N3.frac (-323358144131524003719) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P06U = N3.frac (-323358144131524003719) (11394851455513409845000) := by simp only [q11EdgeS005G010082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-323358144131524003719 : Int) * 11394851455513409845000 = (-323358144131524003719 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 6) = q11EdgeS005G010082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P06LogArgument_exact : q11EdgeS005G010082P06U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P06LogArgument := by
  have hBridge1 : q11EdgeS005G010082P06U = N3.frac (-323358144131524003719) (11394851455513409845000) := by simp only [q11EdgeS005G010082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-323358144131524003719 : Int) * (-323358144131524003719 : Int) * (129842639693216074863882738618942924025000000 : Int) = (104560489376183451485348438626275525830961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P06U * q11EdgeS005G010082P06U) = N3.frac (104560489376183451485348438626275525830961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06U ^ 2) = (q11EdgeS005G010082P06U * q11EdgeS005G010082P06U) := pow_two q11EdgeS005G010082P06U
  have hBridge8 : (q11EdgeS005G010082P06U ^ 2) = N3.frac (104560489376183451485348438626275525830961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((104560489376183451485348438626275525830961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (167780763078665546292307848438626275525830961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P06U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P06LogArgument = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (167780763078665546292307848438626275525830961 : Int) * 129842639693216074863882738618942924025000000 = (167780763078665546292307848438626275525830961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P06U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P06AtanArgument_exact : q11EdgeS005G010082P06U / q11EdgeS005G010082Y = q11EdgeS005G010082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P06U = N3.frac (-323358144131524003719) (11394851455513409845000) := by simp only [q11EdgeS005G010082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-323358144131524003719 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (-323358144131524003719 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P06U / q11EdgeS005G010082Y) = N3.frac (-323358144131524003719) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P06AtanArgument = N3.frac (-323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-323358144131524003719 : Int) * 12948984616150000000000 = (-323358144131524003719 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P06U / q11EdgeS005G010082Y) = q11EdgeS005G010082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P06LogK : Int := 0
def q11EdgeS005G010082P06LogDown : Rat := ((1420772870591 : Rat) / 1099511627776)
def q11EdgeS005G010082P06LogUp : Rat := ((22199576103 : Rat) / 17179869184)
def q11EdgeS005G010082P06LogY : Rat := ((321261242815 : Rat) / 2520284498367)
theorem q11EdgeS005G010082P06LogK_exact : logRed q11EdgeS005G010082P06LogArgument = q11EdgeS005G010082P06LogK := by
  have hBridge1 : q11EdgeS005G010082P06LogArgument = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (22934071083432931705110070044574459429914641 : Int) * 167780763078665546292307848438626275525830961 + (-29635071775884245825496653051241778926468433 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P06LogArgument.num = (167780763078665546292307848438626275525830961 : Int) ∧ q11EdgeS005G010082P06LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (22934071083432931705110070044574459429914641) (-29635071775884245825496653051241778926468433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 167780763078665546292307848438626275525830961 := by decide +kernel
  have hInt6 : (167780763078665546292307848438626275525830961 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 167780763078665546292307848438626275525830961 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (167780763078665546292307848438626275525830961 : Int) * 1 * (129842639693216074863882738618942924025000000 : Int) = (167780763078665546292307848438626275525830961 : Int) * 129842639693216074863882738618942924025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P06LogArgument / pow2z (0 : Int)) = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (167780763078665546292307848438626275525830961 : Int) * 3 ≤ (4 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 129842639693216074863882738618942924025000000 ≤ (167780763078665546292307848438626275525830961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 167780763078665546292307848438626275525830961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G010082P06LogDown_exact : rdn (q11EdgeS005G010082P06LogArgument / pow2z q11EdgeS005G010082P06LogK) = q11EdgeS005G010082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogArgument = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (167780763078665546292307848438626275525830961 : Int) * 1 * (129842639693216074863882738618942924025000000 : Int) = (167780763078665546292307848438626275525830961 : Int) * 129842639693216074863882738618942924025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P06LogArgument / pow2z q11EdgeS005G010082P06LogK) = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (129842639693216074863882738618942924025000000 : Nat) := by decide +kernel
  have hInt17 : (1420772870591 : Int) * 129842639693216074863882738618942924025000000 ≤ (167780763078665546292307848438626275525830961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (167780763078665546292307848438626275525830961 : Int) * 1099511627776 < ((1420772870591 : Int)+1) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P06LogArgument / pow2z q11EdgeS005G010082P06LogK)) = N3.frac (1420772870591) 1099511627776 := root129_rdn_cert (1420772870591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P06LogDown = N3.frac (1420772870591) (1099511627776) := by simp only [q11EdgeS005G010082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1420772870591 : Int) * 1099511627776 = (1420772870591 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P06LogArgument / pow2z q11EdgeS005G010082P06LogK)) = q11EdgeS005G010082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P06LogUp_exact : rup (q11EdgeS005G010082P06LogArgument / pow2z q11EdgeS005G010082P06LogK) = q11EdgeS005G010082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogArgument = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (167780763078665546292307848438626275525830961 : Int) * 1 * (129842639693216074863882738618942924025000000 : Int) = (167780763078665546292307848438626275525830961 : Int) * 129842639693216074863882738618942924025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P06LogArgument / pow2z q11EdgeS005G010082P06LogK) = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (129842639693216074863882738618942924025000000 : Nat) := by decide +kernel
  have hInt17 : ((1420772870592 : Int)-1) * 129842639693216074863882738618942924025000000 < (167780763078665546292307848438626275525830961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (167780763078665546292307848438626275525830961 : Int) * 1099511627776 ≤ (1420772870592 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P06LogArgument / pow2z q11EdgeS005G010082P06LogK)) = N3.frac (1420772870592) 1099511627776 := root129_rup_cert (1420772870592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P06LogUp = N3.frac (22199576103) (17179869184) := by simp only [q11EdgeS005G010082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1420772870592 : Int) * 17179869184 = (22199576103 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P06LogArgument / pow2z q11EdgeS005G010082P06LogK)) = q11EdgeS005G010082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P06LogY_exact : logCoordinate q11EdgeS005G010082P06LogDown = q11EdgeS005G010082P06LogY := by
  have hBridge1 : q11EdgeS005G010082P06LogDown = N3.frac (1420772870591) (1099511627776) := by simp only [q11EdgeS005G010082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1420772870591 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (321261242815 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P06LogDown - (1 : Rat)) = N3.frac (321261242815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1420772870591 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2520284498367 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P06LogDown + (1 : Rat)) = N3.frac (2520284498367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (321261242815 : Int) * 1099511627776 * (2520284498367 : Int) = (321261242815 : Int) * 1099511627776 * (2520284498367 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P06LogDown - (1 : Rat)) / (q11EdgeS005G010082P06LogDown + (1 : Rat))) = N3.frac (321261242815) (2520284498367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P06LogDown = ((q11EdgeS005G010082P06LogDown - (1 : Rat)) / (q11EdgeS005G010082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P06LogDown = N3.frac (321261242815) (2520284498367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (321261242815 : Int) * 2520284498367 = (321261242815 : Int) * 2520284498367 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P06LogDown = q11EdgeS005G010082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P06LogH0 : Rat := ((266829668083708241959515495521002717758420312767777770915095349276519755990266940157082244245264051239807722583776292783064116 : Rat) / 265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191)
def q11EdgeS005G010082P06LogH1 : Rat := ((14063958104987175827965511616975711942061905655253295247218917906164872735169531269386606728329361093 : Rat) / 41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919)
def q11EdgeS005G010082P06LogH2 : Rat := ((6654909569890421669239180299575770014359360195782660717142576577527679089696 : Rat) / 32887956094959569067286527846255070591377279542349758197485685228058485565355)
def q11EdgeS005G010082P06LogH3 : Rat := ((149829009319699808248536023984627183288029899762877 : Rat) / 1035542060444862466327475197965844836672020655049839)
def q11EdgeS005G010082P06LogH4 : Rat := ((2622187131667198317942652 : Rat) / 23290057826599669694111193)
def q11EdgeS005G010082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P06LogP1 : Rat := ((103208786135038389124225 : Rat) / 6351833952709000825666689)
def q11EdgeS005G010082P06LogP2 : Rat := ((10652053535468092428049097418965608762481850625 : Rat) / 40345794562786849337434098622045902727481324222721)
def q11EdgeS005G010082P06LogP3 : Rat := ((1099385515241105911529356605837546166362287130600426748657951018890625 : Rat) / 256269787752931707017817100100688861750991788641686427512875469309546640769)
def q11EdgeS005G010082P06LogP4 : Rat := ((113466244522478287431033353151700877167750245311551912798983603557280103515182532524812890625 : Rat) / 1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841)
def q11EdgeS005G010082P06LogP5 : Rat := ((11710713364466432637406897552266879238612498527697382043351507375122923974999834302638060410821416629328084462890625 : Rat) / 10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449)
def q11EdgeS005G010082P06LogP6 : Rat := ((1208648511121951918490624360029127331553834816340565645934272427711406585223586582804529942685076217320378915976968616134211575605712890625 : Rat) / 65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361)
theorem q11EdgeS005G010082P06LogH6_exact : hsum (q11EdgeS005G010082P06LogY ^ 2) 6 0 = q11EdgeS005G010082P06LogH6 := by
  have hBridge1 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge8 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P06LogH5_exact : hsum (q11EdgeS005G010082P06LogY ^ 2) 5 1 = q11EdgeS005G010082P06LogH5 := by
  have hBridge1 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge8 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103208786135038389124225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6351833952709000825666689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH6)) = q11EdgeS005G010082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 5 0 q11EdgeS005G010082P06LogH6 q11EdgeS005G010082P06LogH5 q11EdgeS005G010082P06LogH6_exact hBridge32
theorem q11EdgeS005G010082P06LogH4_exact : hsum (q11EdgeS005G010082P06LogY ^ 2) 4 2 = q11EdgeS005G010082P06LogH4 := by
  have hBridge1 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge8 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogH4 = N3.frac (2622187131667198317942652) (23290057826599669694111193) := by simp only [q11EdgeS005G010082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69870173479799009082333579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103208786135038389124225 : Int) * (1 : Int) * (69870173479799009082333579 : Int) = (103208786135038389124225 : Int) * 6351833952709000825666689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH5) = N3.frac (103208786135038389124225) (69870173479799009082333579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69870173479799009082333579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23290057826599669694111193 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69870173479799009082333579 + (103208786135038389124225 : Int) * 9) * (23290057826599669694111193 : Int) = (2622187131667198317942652 : Int) * 9 * 69870173479799009082333579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH5)) = N3.frac (2622187131667198317942652) (23290057826599669694111193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23290057826599669694111193 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23290057826599669694111193 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2622187131667198317942652 : Int) * 23290057826599669694111193 = (2622187131667198317942652 : Int) * 23290057826599669694111193 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH5)) = q11EdgeS005G010082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 4 1 q11EdgeS005G010082P06LogH5 q11EdgeS005G010082P06LogH4 q11EdgeS005G010082P06LogH5_exact hBridge32
theorem q11EdgeS005G010082P06LogH3_exact : hsum (q11EdgeS005G010082P06LogY ^ 2) 3 3 = q11EdgeS005G010082P06LogH3 := by
  have hBridge1 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge8 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogH3 = N3.frac (149829009319699808248536023984627183288029899762877) (1035542060444862466327475197965844836672020655049839) := by simp only [q11EdgeS005G010082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P06LogH4 = N3.frac (2622187131667198317942652) (23290057826599669694111193) := by simp only [q11EdgeS005G010082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23290057826599669694111193 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (147934580063551780903925028280834976667431522149977 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103208786135038389124225 : Int) * (2622187131667198317942652 : Int) * (147934580063551780903925028280834976667431522149977 : Int) = (270632750878289620658713671970315231514053944700 : Int) * 6351833952709000825666689 * 23290057826599669694111193 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH4) = N3.frac (270632750878289620658713671970315231514053944700) (147934580063551780903925028280834976667431522149977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (147934580063551780903925028280834976667431522149977 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1035542060444862466327475197965844836672020655049839 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 147934580063551780903925028280834976667431522149977 + (270632750878289620658713671970315231514053944700 : Int) * 7) * (1035542060444862466327475197965844836672020655049839 : Int) = (149829009319699808248536023984627183288029899762877 : Int) * 7 * 147934580063551780903925028280834976667431522149977 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH4)) = N3.frac (149829009319699808248536023984627183288029899762877) (1035542060444862466327475197965844836672020655049839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1035542060444862466327475197965844836672020655049839 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1035542060444862466327475197965844836672020655049839 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149829009319699808248536023984627183288029899762877 : Int) * 1035542060444862466327475197965844836672020655049839 = (149829009319699808248536023984627183288029899762877 : Int) * 1035542060444862466327475197965844836672020655049839 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH4)) = q11EdgeS005G010082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 3 2 q11EdgeS005G010082P06LogH4 q11EdgeS005G010082P06LogH3 q11EdgeS005G010082P06LogH4_exact hBridge32
theorem q11EdgeS005G010082P06LogH2_exact : hsum (q11EdgeS005G010082P06LogY ^ 2) 2 4 = q11EdgeS005G010082P06LogH2 := by
  have hBridge1 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge8 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogH2 = N3.frac (6654909569890421669239180299575770014359360195782660717142576577527679089696) (32887956094959569067286527846255070591377279542349758197485685228058485565355) := by simp only [q11EdgeS005G010082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P06LogH3 = N3.frac (149829009319699808248536023984627183288029899762877) (1035542060444862466327475197965844836672020655049839) := by simp only [q11EdgeS005G010082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1035542060444862466327475197965844836672020655049839 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6577591218991913813457305569251014118275455908469951639497137045611697113071 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103208786135038389124225 : Int) * (149829009319699808248536023984627183288029899762877 : Int) * (6577591218991913813457305569251014118275455908469951639497137045611697113071 : Int) = (15463670179701571156374946064951179216780857462541815529087906383196395325 : Int) * 6351833952709000825666689 * 1035542060444862466327475197965844836672020655049839 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH3) = N3.frac (15463670179701571156374946064951179216780857462541815529087906383196395325) (6577591218991913813457305569251014118275455908469951639497137045611697113071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6577591218991913813457305569251014118275455908469951639497137045611697113071 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32887956094959569067286527846255070591377279542349758197485685228058485565355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6577591218991913813457305569251014118275455908469951639497137045611697113071 + (15463670179701571156374946064951179216780857462541815529087906383196395325 : Int) * 5) * (32887956094959569067286527846255070591377279542349758197485685228058485565355 : Int) = (6654909569890421669239180299575770014359360195782660717142576577527679089696 : Int) * 5 * 6577591218991913813457305569251014118275455908469951639497137045611697113071 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH3)) = N3.frac (6654909569890421669239180299575770014359360195782660717142576577527679089696) (32887956094959569067286527846255070591377279542349758197485685228058485565355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32887956094959569067286527846255070591377279542349758197485685228058485565355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32887956094959569067286527846255070591377279542349758197485685228058485565355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6654909569890421669239180299575770014359360195782660717142576577527679089696 : Int) * 32887956094959569067286527846255070591377279542349758197485685228058485565355 = (6654909569890421669239180299575770014359360195782660717142576577527679089696 : Int) * 32887956094959569067286527846255070591377279542349758197485685228058485565355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH3)) = q11EdgeS005G010082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 2 3 q11EdgeS005G010082P06LogH3 q11EdgeS005G010082P06LogH2 q11EdgeS005G010082P06LogH3_exact hBridge32
theorem q11EdgeS005G010082P06LogH1_exact : hsum (q11EdgeS005G010082P06LogY ^ 2) 1 5 = q11EdgeS005G010082P06LogH1 := by
  have hBridge1 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge8 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogH1 = N3.frac (14063958104987175827965511616975711942061905655253295247218917906164872735169531269386606728329361093) (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919) := by simp only [q11EdgeS005G010082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P06LogH2 = N3.frac (6654909569890421669239180299575770014359360195782660717142576577527679089696) (32887956094959569067286527846255070591377279542349758197485685228058485565355) := by simp only [q11EdgeS005G010082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32887956094959569067286527846255070591377279542349758197485685228058485565355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103208786135038389124225 : Int) * (6654909569890421669239180299575770014359360195782660717142576577527679089696 : Int) * (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 : Int) = (137369027709368168319132186483743786678743734486369126081836267035257178434123446316182054932297120 : Int) * 6351833952709000825666689 * 32887956094959569067286527846255070591377279542349758197485685228058485565355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH2) = N3.frac (137369027709368168319132186483743786678743734486369126081836267035257178434123446316182054932297120) (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 + (137369027709368168319132186483743786678743734486369126081836267035257178434123446316182054932297120 : Int) * 3) * (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 : Int) = (14063958104987175827965511616975711942061905655253295247218917906164872735169531269386606728329361093 : Int) * 3 * 41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH2)) = N3.frac (14063958104987175827965511616975711942061905655253295247218917906164872735169531269386606728329361093) (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14063958104987175827965511616975711942061905655253295247218917906164872735169531269386606728329361093 : Int) * 41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 = (14063958104987175827965511616975711942061905655253295247218917906164872735169531269386606728329361093 : Int) * 41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH2)) = q11EdgeS005G010082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 1 4 q11EdgeS005G010082P06LogH2 q11EdgeS005G010082P06LogH1 q11EdgeS005G010082P06LogH2_exact hBridge32
theorem q11EdgeS005G010082P06LogH0_exact : hsum (q11EdgeS005G010082P06LogY ^ 2) 0 6 = q11EdgeS005G010082P06LogH0 := by
  have hBridge1 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge8 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P06LogH0 = N3.frac (266829668083708241959515495521002717758420312767777770915095349276519755990266940157082244245264051239807722583776292783064116) (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191) := by simp only [q11EdgeS005G010082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P06LogH1 = N3.frac (14063958104987175827965511616975711942061905655253295247218917906164872735169531269386606728329361093) (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919) := by simp only [q11EdgeS005G010082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103208786135038389124225 : Int) * (14063958104987175827965511616975711942061905655253295247218917906164872735169531269386606728329361093 : Int) * (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 : Int) = (1451524044269761209980921588917195974572112492928136018923069000478578437298874485943079105119832579273871902224714058777925 : Int) * 6351833952709000825666689 * 41779767231833422978939138291475904466149485762300778363411244917388846670206223469211274020191191919 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH1) = N3.frac (1451524044269761209980921588917195974572112492928136018923069000478578437298874485943079105119832579273871902224714058777925) (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 + (1451524044269761209980921588917195974572112492928136018923069000478578437298874485943079105119832579273871902224714058777925 : Int) * 1) * (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 : Int) = (266829668083708241959515495521002717758420312767777770915095349276519755990266940157082244245264051239807722583776292783064116 : Int) * 1 * 265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH1)) = N3.frac (266829668083708241959515495521002717758420312767777770915095349276519755990266940157082244245264051239807722583776292783064116) (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (266829668083708241959515495521002717758420312767777770915095349276519755990266940157082244245264051239807722583776292783064116 : Int) * 265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 = (266829668083708241959515495521002717758420312767777770915095349276519755990266940157082244245264051239807722583776292783064116 : Int) * 265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P06LogY ^ 2) * q11EdgeS005G010082P06LogH1)) = q11EdgeS005G010082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 0 5 q11EdgeS005G010082P06LogH1 q11EdgeS005G010082P06LogH0 q11EdgeS005G010082P06LogH1_exact hBridge32
theorem q11EdgeS005G010082P06LogP0_exact : (q11EdgeS005G010082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P06LogP0 := by
  have hBridge1 : q11EdgeS005G010082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P06LogP1_exact : (q11EdgeS005G010082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P06LogP1 := by
  have hBridge1 : q11EdgeS005G010082P06LogP1 = N3.frac (103208786135038389124225) (6351833952709000825666689) := by simp only [q11EdgeS005G010082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge10 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (103208786135038389124225 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 1 * 6351833952709000825666689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P06LogP0 * (q11EdgeS005G010082P06LogY ^ 2)) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (103208786135038389124225 : Int) * 6351833952709000825666689 = (103208786135038389124225 : Int) * 6351833952709000825666689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P06LogP0 * (q11EdgeS005G010082P06LogY ^ 2)) = q11EdgeS005G010082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 0 q11EdgeS005G010082P06LogP0 q11EdgeS005G010082P06LogP1 q11EdgeS005G010082P06LogP0_exact hBridge19
theorem q11EdgeS005G010082P06LogP2_exact : (q11EdgeS005G010082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P06LogP2 := by
  have hBridge1 : q11EdgeS005G010082P06LogP2 = N3.frac (10652053535468092428049097418965608762481850625) (40345794562786849337434098622045902727481324222721) := by simp only [q11EdgeS005G010082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P06LogP1 = N3.frac (103208786135038389124225) (6351833952709000825666689) := by simp only [q11EdgeS005G010082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge10 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge9.trans hBridge8
  have hInt11 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40345794562786849337434098622045902727481324222721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103208786135038389124225 : Int) * (103208786135038389124225 : Int) * (40345794562786849337434098622045902727481324222721 : Int) = (10652053535468092428049097418965608762481850625 : Int) * 6351833952709000825666689 * 6351833952709000825666689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P06LogP1 * (q11EdgeS005G010082P06LogY ^ 2)) = N3.frac (10652053535468092428049097418965608762481850625) (40345794562786849337434098622045902727481324222721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40345794562786849337434098622045902727481324222721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40345794562786849337434098622045902727481324222721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10652053535468092428049097418965608762481850625 : Int) * 40345794562786849337434098622045902727481324222721 = (10652053535468092428049097418965608762481850625 : Int) * 40345794562786849337434098622045902727481324222721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P06LogP1 * (q11EdgeS005G010082P06LogY ^ 2)) = q11EdgeS005G010082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 1 q11EdgeS005G010082P06LogP1 q11EdgeS005G010082P06LogP2 q11EdgeS005G010082P06LogP1_exact hBridge19
theorem q11EdgeS005G010082P06LogP3_exact : (q11EdgeS005G010082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P06LogP3 := by
  have hBridge1 : q11EdgeS005G010082P06LogP3 = N3.frac (1099385515241105911529356605837546166362287130600426748657951018890625) (256269787752931707017817100100688861750991788641686427512875469309546640769) := by simp only [q11EdgeS005G010082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P06LogP2 = N3.frac (10652053535468092428049097418965608762481850625) (40345794562786849337434098622045902727481324222721) := by simp only [q11EdgeS005G010082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge10 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge9.trans hBridge8
  have hInt11 : (40345794562786849337434098622045902727481324222721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (256269787752931707017817100100688861750991788641686427512875469309546640769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10652053535468092428049097418965608762481850625 : Int) * (103208786135038389124225 : Int) * (256269787752931707017817100100688861750991788641686427512875469309546640769 : Int) = (1099385515241105911529356605837546166362287130600426748657951018890625 : Int) * 40345794562786849337434098622045902727481324222721 * 6351833952709000825666689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P06LogP2 * (q11EdgeS005G010082P06LogY ^ 2)) = N3.frac (1099385515241105911529356605837546166362287130600426748657951018890625) (256269787752931707017817100100688861750991788641686427512875469309546640769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256269787752931707017817100100688861750991788641686427512875469309546640769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (256269787752931707017817100100688861750991788641686427512875469309546640769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099385515241105911529356605837546166362287130600426748657951018890625 : Int) * 256269787752931707017817100100688861750991788641686427512875469309546640769 = (1099385515241105911529356605837546166362287130600426748657951018890625 : Int) * 256269787752931707017817100100688861750991788641686427512875469309546640769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P06LogP2 * (q11EdgeS005G010082P06LogY ^ 2)) = q11EdgeS005G010082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 2 q11EdgeS005G010082P06LogP2 q11EdgeS005G010082P06LogP3 q11EdgeS005G010082P06LogP2_exact hBridge19
theorem q11EdgeS005G010082P06LogP4_exact : (q11EdgeS005G010082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P06LogP4 := by
  have hBridge1 : q11EdgeS005G010082P06LogP4 = N3.frac (113466244522478287431033353151700877167750245311551912798983603557280103515182532524812890625) (1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841) := by simp only [q11EdgeS005G010082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P06LogP3 = N3.frac (1099385515241105911529356605837546166362287130600426748657951018890625) (256269787752931707017817100100688861750991788641686427512875469309546640769) := by simp only [q11EdgeS005G010082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge10 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge9.trans hBridge8
  have hInt11 : (256269787752931707017817100100688861750991788641686427512875469309546640769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099385515241105911529356605837546166362287130600426748657951018890625 : Int) * (103208786135038389124225 : Int) * (1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841 : Int) = (113466244522478287431033353151700877167750245311551912798983603557280103515182532524812890625 : Int) * 256269787752931707017817100100688861750991788641686427512875469309546640769 * 6351833952709000825666689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P06LogP3 * (q11EdgeS005G010082P06LogY ^ 2)) = N3.frac (113466244522478287431033353151700877167750245311551912798983603557280103515182532524812890625) (1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (113466244522478287431033353151700877167750245311551912798983603557280103515182532524812890625 : Int) * 1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841 = (113466244522478287431033353151700877167750245311551912798983603557280103515182532524812890625 : Int) * 1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P06LogP3 * (q11EdgeS005G010082P06LogY ^ 2)) = q11EdgeS005G010082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 3 q11EdgeS005G010082P06LogP3 q11EdgeS005G010082P06LogP4 q11EdgeS005G010082P06LogP3_exact hBridge19
theorem q11EdgeS005G010082P06LogP5_exact : (q11EdgeS005G010082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P06LogP5 := by
  have hBridge1 : q11EdgeS005G010082P06LogP5 = N3.frac (11710713364466432637406897552266879238612498527697382043351507375122923974999834302638060410821416629328084462890625) (10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449) := by simp only [q11EdgeS005G010082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P06LogP4 = N3.frac (113466244522478287431033353151700877167750245311551912798983603557280103515182532524812890625) (1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841) := by simp only [q11EdgeS005G010082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge10 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge9.trans hBridge8
  have hInt11 : (1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (113466244522478287431033353151700877167750245311551912798983603557280103515182532524812890625 : Int) * (103208786135038389124225 : Int) * (10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449 : Int) = (11710713364466432637406897552266879238612498527697382043351507375122923974999834302638060410821416629328084462890625 : Int) * 1627783138902600895283343050317243031148681263466264092080957594183981039098943771527711974812643841 * 6351833952709000825666689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P06LogP4 * (q11EdgeS005G010082P06LogY ^ 2)) = N3.frac (11710713364466432637406897552266879238612498527697382043351507375122923974999834302638060410821416629328084462890625) (10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11710713364466432637406897552266879238612498527697382043351507375122923974999834302638060410821416629328084462890625 : Int) * 10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449 = (11710713364466432637406897552266879238612498527697382043351507375122923974999834302638060410821416629328084462890625 : Int) * 10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P06LogP4 * (q11EdgeS005G010082P06LogY ^ 2)) = q11EdgeS005G010082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 4 q11EdgeS005G010082P06LogP4 q11EdgeS005G010082P06LogP5 q11EdgeS005G010082P06LogP4_exact hBridge19
theorem q11EdgeS005G010082P06LogP6_exact : (q11EdgeS005G010082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P06LogP6 := by
  have hBridge1 : q11EdgeS005G010082P06LogP6 = N3.frac (1208648511121951918490624360029127331553834816340565645934272427711406585223586582804529942685076217320378915976968616134211575605712890625) (65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361) := by simp only [q11EdgeS005G010082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P06LogP5 = N3.frac (11710713364466432637406897552266879238612498527697382043351507375122923974999834302638060410821416629328084462890625) (10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449) := by simp only [q11EdgeS005G010082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge10 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge9.trans hBridge8
  have hInt11 : (10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11710713364466432637406897552266879238612498527697382043351507375122923974999834302638060410821416629328084462890625 : Int) * (103208786135038389124225 : Int) * (65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361 : Int) = (1208648511121951918490624360029127331553834816340565645934272427711406585223586582804529942685076217320378915976968616134211575605712890625 : Int) * 10339408209328771977254593789561773575994085724994141619331387543222383541024729831343084356109515012748072104476035534712449 * 6351833952709000825666689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P06LogP5 * (q11EdgeS005G010082P06LogY ^ 2)) = N3.frac (1208648511121951918490624360029127331553834816340565645934272427711406585223586582804529942685076217320378915976968616134211575605712890625) (65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1208648511121951918490624360029127331553834816340565645934272427711406585223586582804529942685076217320378915976968616134211575605712890625 : Int) * 65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361 = (1208648511121951918490624360029127331553834816340565645934272427711406585223586582804529942685076217320378915976968616134211575605712890625 : Int) * 65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P06LogP5 * (q11EdgeS005G010082P06LogY ^ 2)) = q11EdgeS005G010082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06LogY ^ 2) 5 q11EdgeS005G010082P06LogP5 q11EdgeS005G010082P06LogP6 q11EdgeS005G010082P06LogP5_exact hBridge19
def q11EdgeS005G010082P06LogPositive : QI := ⟨((281843194511 : Rat) / 1099511627776), ((281843194523 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P06LogPositive_exact : logPos q11EdgeS005G010082P06LogArgument q11EdgeS005G010082P06LogK = q11EdgeS005G010082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P06LogArgument q11EdgeS005G010082P06LogK q11EdgeS005G010082P06LogDown q11EdgeS005G010082P06LogUp q11EdgeS005G010082P06LogY q11EdgeS005G010082P06LogH0 q11EdgeS005G010082P06LogP6 q11EdgeS005G010082P06LogPositive
    q11EdgeS005G010082P06LogDown_exact q11EdgeS005G010082P06LogUp_exact q11EdgeS005G010082P06LogY_exact q11EdgeS005G010082P06LogH0_exact q11EdgeS005G010082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P06LogDown = N3.frac (1420772870591) (1099511627776) := by simp only [q11EdgeS005G010082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P06LogUp = N3.frac (22199576103) (17179869184) := by simp only [q11EdgeS005G010082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P06LogY = N3.frac (321261242815) (2520284498367) := by simp only [q11EdgeS005G010082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P06LogH0 = N3.frac (266829668083708241959515495521002717758420312767777770915095349276519755990266940157082244245264051239807722583776292783064116) (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191) := by simp only [q11EdgeS005G010082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P06LogP6 = N3.frac (1208648511121951918490624360029127331553834816340565645934272427711406585223586582804529942685076217320378915976968616134211575605712890625) (65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361) := by simp only [q11EdgeS005G010082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1420772870591 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2520284498367 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2520284498367 ≤ (321261242815 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G010082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (321261242815 : Int) * (266829668083708241959515495521002717758420312767777770915095349276519755990266940157082244245264051239807722583776292783064116 : Int) * (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 : Int) = (85722030788486049265772679006327899042062780610917299169913891752801247907333698238471473110402910779142470558898714775420493089989326540 : Int) * 2520284498367 * 265378144039438480749534573932085521783848200274849634896172280276041177552968065671139165140144218660533850681551578724286191 := by decide +kernel
  have hBridge21 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0) = N3.frac (85722030788486049265772679006327899042062780610917299169913891752801247907333698238471473110402910779142470558898714775420493089989326540) (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (85722030788486049265772679006327899042062780610917299169913891752801247907333698238471473110402910779142470558898714775420493089989326540 : Int) * (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 : Int) = (171444061576972098531545358012655798084125561221834598339827783505602495814667396476942946220805821558284941117797429550840986179978653080 : Int) * 1 * 668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) = N3.frac (171444061576972098531545358012655798084125561221834598339827783505602495814667396476942946220805821558284941117797429550840986179978653080) (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (165517678573455041174708444361930542781817081607032386825583210962191167947285226853294119020174744644707747213530740562591285870351640546880153585545982560247487 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (321261242815 : Int) * (1208648511121951918490624360029127331553834816340565645934272427711406585223586582804529942685076217320378915976968616134211575605712890625 : Int) * (165517678573455041174708444361930542781817081607032386825583210962191167947285226853294119020174744644707747213530740562591285870351640546880153585545982560247487 : Int) = (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375 : Int) * 2520284498367 * 65674204114932665932910942328286394493918747592028479976512857482493212260836680333208579429943069861281446716433538773312002945369914133372332911361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) = N3.frac (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375) (165517678573455041174708444361930542781817081607032386825583210962191167947285226853294119020174744644707747213530740562591285870351640546880153585545982560247487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2520284498367 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (321261242815 : Int) * (321261242815 : Int) * (6351833952709000825666689 : Int) = (103208786135038389124225 : Int) * 2520284498367 * 2520284498367 := by decide +kernel
  have hBridge36 : (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) = N3.frac (103208786135038389124225) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G010082P06LogY ^ 2) = (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogY) := pow_two q11EdgeS005G010082P06LogY
  have hBridge38 : (q11EdgeS005G010082P06LogY ^ 2) = N3.frac (103208786135038389124225) (6351833952709000825666689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6351833952709000825666689 - (103208786135038389124225 : Int) * 1) * (6351833952709000825666689 : Int) = (6248625166573962436542464 : Int) * 1 * 6351833952709000825666689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2)) = N3.frac (6248625166573962436542464) (6351833952709000825666689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (165517678573455041174708444361930542781817081607032386825583210962191167947285226853294119020174744644707747213530740562591285870351640546880153585545982560247487 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6351833952709000825666689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (162828238198180424445446807042835935749906399595325985524995929861273806131274332140848965931077526586356521427441542541949039326044881848922351877420565305229312 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6248625166573962436542464 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375 : Int) * 6351833952709000825666689 * (162828238198180424445446807042835935749906399595325985524995929861273806131274332140848965931077526586356521427441542541949039326044881848922351877420565305229312 : Int) = (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375 : Int) * 165517678573455041174708444361930542781817081607032386825583210962191167947285226853294119020174744644707747213530740562591285870351640546880153585545982560247487 * (6248625166573962436542464 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))) = N3.frac (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375) (162828238198180424445446807042835935749906399595325985524995929861273806131274332140848965931077526586356521427441542541949039326044881848922351877420565305229312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (162828238198180424445446807042835935749906399595325985524995929861273806131274332140848965931077526586356521427441542541949039326044881848922351877420565305229312 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375 : Int) * (81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656 : Int) = (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375 : Int) * 1 * 162828238198180424445446807042835935749906399595325985524995929861273806131274332140848965931077526586356521427441542541949039326044881848922351877420565305229312 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2)))) = N3.frac (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375) (81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G010082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G010082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G010082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G010082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((22199576103 : Int) * 1099511627776 - (1420772870591 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G010082P06LogUp - q11EdgeS005G010082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1420772870591 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1420772870591 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1420772870591 : Int) = (1 : Int) * 1099511627776 * (1420772870591 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G010082P06LogUp - q11EdgeS005G010082P06LogDown) / q11EdgeS005G010082P06LogDown) = N3.frac (1) (1420772870591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((171444061576972098531545358012655798084125561221834598339827783505602495814667396476942946220805821558284941117797429550840986179978653080 : Int) * 81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656 - (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375 : Int) * 668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097) * (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) = (1606934516714387450359917264318324922903523840989858347724999549513040580884109161783368075005452613580061151319032923242908959329569524803580246441865932434161805 : Int) * 668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 * 81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) = N3.frac (1606934516714387450359917264318324922903523840989858347724999549513040580884109161783368075005452613580061151319032923242908959329569524803580246441865932434161805) (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G010082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1606934516714387450359917264318324922903523840989858347724999549513040580884109161783368075005452613580061151319032923242908959329569524803580246441865932434161805 : Int) * 1 + (0 : Int) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512) * (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) = (1606934516714387450359917264318324922903523840989858347724999549513040580884109161783368075005452613580061151319032923242908959329569524803580246441865932434161805 : Int) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) + ((q11EdgeS005G010082P06LogK : Rat) * L2.lo)) = N3.frac (1606934516714387450359917264318324922903523840989858347724999549513040580884109161783368075005452613580061151319032923242908959329569524803580246441865932434161805) (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((171444061576972098531545358012655798084125561221834598339827783505602495814667396476942946220805821558284941117797429550840986179978653080 : Int) * 81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656 + (388291922809537623362971560828271456134869538176787389712937611929353725720704640243542197598888303729343959573483397535527471619250659656253662109375 : Int) * 668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097) * (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) = (1606934516774184406472586058316222543271077645234628256604224807528832973121229635544356589602958112010289950093351893017225402550040755432944848028928996399005555 : Int) * 668828422628001682520197329831149233995149312432575163610652653523912967457718101961957284004675545380898716525377101646374532684580150097 * 81414119099090212222723403521417967874953199797662992762497964930636903065637166070424482965538763293178260713720771270974519663022440924461175938710282652614656 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) = N3.frac (1606934516774184406472586058316222543271077645234628256604224807528832973121229635544356589602958112010289950093351893017225402550040755432944848028928996399005555) (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1420772870591 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1606934516774184406472586058316222543271077645234628256604224807528832973121229635544356589602958112010289950093351893017225402550040755432944848028928996399005555 : Int) * 1420772870591 + (1 : Int) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512) * (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) = (1606934516778596714238585469926217636863793899179620949421430255003167082444648503280698930483414508765667714514730848051693041957101409064710692244978741644771187 : Int) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 * 1420772870591 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) + ((q11EdgeS005G010082P06LogUp - q11EdgeS005G010082P06LogDown) / q11EdgeS005G010082P06LogDown)) = N3.frac (1606934516778596714238585469926217636863793899179620949421430255003167082444648503280698930483414508765667714514730848051693041957101409064710692244978741644771187) (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G010082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1606934516778596714238585469926217636863793899179620949421430255003167082444648503280698930483414508765667714514730848051693041957101409064710692244978741644771187 : Int) * 1 + (0 : Int) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512) * (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Int) = (1606934516778596714238585469926217636863793899179620949421430255003167082444648503280698930483414508765667714514730848051693041957101409064710692244978741644771187 : Int) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) + ((q11EdgeS005G010082P06LogUp - q11EdgeS005G010082P06LogDown) / q11EdgeS005G010082P06LogDown)) + ((q11EdgeS005G010082P06LogK : Rat) * L2.hi)) = N3.frac (1606934516778596714238585469926217636863793899179620949421430255003167082444648503280698930483414508765667714514730848051693041957101409064710692244978741644771187) (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Nat) := by decide +kernel
  have hInt113 : (281843194511 : Int) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 ≤ (1606934516714387450359917264318324922903523840989858347724999549513040580884109161783368075005452613580061151319032923242908959329569524803580246441865932434161805 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1606934516714387450359917264318324922903523840989858347724999549513040580884109161783368075005452613580061151319032923242908959329569524803580246441865932434161805 : Int) * 1099511627776 < ((281843194511 : Int)+1) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) + ((q11EdgeS005G010082P06LogK : Rat) * L2.lo))) = N3.frac (281843194511) 1099511627776 := root129_rdn_cert (281843194511 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 : Nat) := by decide +kernel
  have hInt117 : ((281843194523 : Int)-1) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 < (1606934516778596714238585469926217636863793899179620949421430255003167082444648503280698930483414508765667714514730848051693041957101409064710692244978741644771187 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1606934516778596714238585469926217636863793899179620949421430255003167082444648503280698930483414508765667714514730848051693041957101409064710692244978741644771187 : Int) * 1099511627776 ≤ (281843194523 : Int) * 6268887170629946341149702071149183526371396384420050442712343299659041536054061787422685188346484773574726074956499387865038014052727951183510547280691764251328512 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) + ((q11EdgeS005G010082P06LogUp - q11EdgeS005G010082P06LogDown) / q11EdgeS005G010082P06LogDown)) + ((q11EdgeS005G010082P06LogK : Rat) * L2.hi))) = N3.frac (281843194523) 1099511627776 := root129_rup_cert (281843194523 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G010082P06LogPositive.lo = N3.frac (281843194511) (1099511627776) := by simp only [q11EdgeS005G010082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G010082P06LogPositive.hi = N3.frac (281843194523) (1099511627776) := by simp only [q11EdgeS005G010082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (281843194511 : Int) * 1099511627776 = (281843194511 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) + ((q11EdgeS005G010082P06LogK : Rat) * L2.lo))) = q11EdgeS005G010082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (281843194523 : Int) * 1099511627776 = (281843194523 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P06LogY * q11EdgeS005G010082P06LogP6) / ((1 : Rat) - (q11EdgeS005G010082P06LogY ^ 2))))) + ((q11EdgeS005G010082P06LogUp - q11EdgeS005G010082P06LogDown) / q11EdgeS005G010082P06LogDown)) + ((q11EdgeS005G010082P06LogK : Rat) * L2.hi))) = q11EdgeS005G010082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G010082P06LogValue : QI := ⟨((281843194511 : Rat) / 1099511627776), ((281843194523 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P06LogValue_exact : logI q11EdgeS005G010082P06LogArgument = q11EdgeS005G010082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P06LogArgument q11EdgeS005G010082P06LogK q11EdgeS005G010082P06LogPositive q11EdgeS005G010082P06LogValue q11EdgeS005G010082P06LogK_exact q11EdgeS005G010082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P06LogArgument = N3.frac (167780763078665546292307848438626275525830961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (167780763078665546292307848438626275525830961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P06LogPositive.lo = N3.frac (281843194511) (1099511627776) := by simp only [q11EdgeS005G010082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P06LogPositive.hi = N3.frac (281843194523) (1099511627776) := by simp only [q11EdgeS005G010082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P06LogValue.lo = N3.frac (281843194511) (1099511627776) := by simp only [q11EdgeS005G010082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P06LogValue.hi = N3.frac (281843194523) (1099511627776) := by simp only [q11EdgeS005G010082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (281843194511 : Int) * 1099511627776 = (281843194511 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P06LogPositive.lo = q11EdgeS005G010082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (281843194523 : Int) * 1099511627776 = (281843194523 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P06LogPositive.hi = q11EdgeS005G010082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P06AtanMagnitude : Rat := ((323358144131524003719 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P06AtanReduced : Rat := ((323358144131524003719 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P06AtanRatio : Rat := ((323358144131524003719 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P06AtanDown : Rat := ((27456673241 : Rat) / 1099511627776)
def q11EdgeS005G010082P06AtanUp : Rat := ((13728336621 : Rat) / 549755813888)
def q11EdgeS005G010082P06AtanIndex : Nat := 0
theorem q11EdgeS005G010082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P06AtanArgument = q11EdgeS005G010082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P06AtanArgument = N3.frac (-323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-323358144131524003719 : Int) * 1 < (0 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G010082P06AtanArgument) = N3.frac (323358144131524003719) (12948984616150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-323358144131524003719) (12948984616150000000000))
  have hBridge8 : q11EdgeS005G010082P06AtanMagnitude = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (323358144131524003719 : Int) * 12948984616150000000000 = (323358144131524003719 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G010082P06AtanArgument) = q11EdgeS005G010082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G010082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P06AtanMagnitude = q11EdgeS005G010082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P06AtanMagnitude = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (323358144131524003719 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P06AtanReduced = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (323358144131524003719 : Int) * 12948984616150000000000 = (323358144131524003719 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P06AtanMagnitude = q11EdgeS005G010082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P06AtanIndex_exact : atIdx q11EdgeS005G010082P06AtanReduced = q11EdgeS005G010082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P06AtanReduced = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (323358144131524003719 : Int) * 8 < (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G010082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G010082P06AtanIndex]
theorem q11EdgeS005G010082P06AtanRatio_exact : (q11EdgeS005G010082P06AtanReduced - (q11EdgeS005G010082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P06AtanReduced * ((q11EdgeS005G010082P06AtanIndex : Rat) / 4)) = q11EdgeS005G010082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P06AtanReduced = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G010082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G010082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G010082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((323358144131524003719 : Int) * 1 - (0 : Int) * 12948984616150000000000) * (12948984616150000000000 : Int) = (323358144131524003719 : Int) * 12948984616150000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P06AtanReduced - ((q11EdgeS005G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (323358144131524003719) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (323358144131524003719 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12948984616150000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P06AtanReduced * ((q11EdgeS005G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P06AtanReduced * ((q11EdgeS005G010082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (323358144131524003719 : Int) * 1 * (12948984616150000000000 : Int) = (323358144131524003719 : Int) * 12948984616150000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P06AtanReduced - ((q11EdgeS005G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P06AtanReduced * ((q11EdgeS005G010082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (323358144131524003719) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P06AtanRatio = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (323358144131524003719 : Int) * 12948984616150000000000 = (323358144131524003719 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P06AtanReduced - ((q11EdgeS005G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P06AtanReduced * ((q11EdgeS005G010082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P06AtanDown_exact : rdn q11EdgeS005G010082P06AtanRatio = q11EdgeS005G010082P06AtanDown := by
  have hBridge1 : q11EdgeS005G010082P06AtanRatio = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12948984616150000000000 : Nat) := by decide +kernel
  have hInt3 : (27456673241 : Int) * 12948984616150000000000 ≤ (323358144131524003719 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (323358144131524003719 : Int) * 1099511627776 < ((27456673241 : Int)+1) * 12948984616150000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P06AtanRatio) = N3.frac (27456673241) 1099511627776 := root129_rdn_cert (27456673241 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27456673241 : Int) * 1099511627776 = (27456673241 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P06AtanRatio) = q11EdgeS005G010082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P06AtanUp_exact : rup q11EdgeS005G010082P06AtanRatio = q11EdgeS005G010082P06AtanUp := by
  have hBridge1 : q11EdgeS005G010082P06AtanRatio = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12948984616150000000000 : Nat) := by decide +kernel
  have hInt3 : ((27456673242 : Int)-1) * 12948984616150000000000 < (323358144131524003719 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (323358144131524003719 : Int) * 1099511627776 ≤ (27456673242 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P06AtanRatio) = N3.frac (27456673242) 1099511627776 := root129_rup_cert (27456673242 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P06AtanUp = N3.frac (13728336621) (549755813888) := by simp only [q11EdgeS005G010082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27456673242 : Int) * 549755813888 = (13728336621 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P06AtanRatio) = q11EdgeS005G010082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P06AtanH0 : Rat := ((8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G010082P06AtanH1 : Rat := ((2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G010082P06AtanH2 : Rat := ((1223879898855886354575109641738747627558510872510601342779320668744594081493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G010082P06AtanH3 : Rat := ((144618522287813711255283250071413200814185464124255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G010082P06AtanH4 : Rat := ((13291399195611753512771207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G010082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P06AtanP1 : Rat := ((753868905463045444081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G010082P06AtanP2 : Rat := ((568318326624050149003575485894170497934561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G010082P06AtanP3 : Rat := ((428437514846662244425416399416056089683903792310942691522783441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G010082P06AtanP4 : Rat := ((322985720376760548432963764787407947099534109164085380804333987050710757567038262721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G010082P06AtanP5 : Rat := ((243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G010082P06AtanP6 : Rat := ((183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G010082P06AtanH6_exact : hsum (-q11EdgeS005G010082P06AtanDown ^ 2) 6 0 = q11EdgeS005G010082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge8 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (-753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P06AtanH5_exact : hsum (-q11EdgeS005G010082P06AtanDown ^ 2) 5 1 = q11EdgeS005G010082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge8 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (-753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-753868905463045444081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH6)) = q11EdgeS005G010082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P06AtanDown ^ 2) 5 0 q11EdgeS005G010082P06AtanH6 q11EdgeS005G010082P06AtanH5 q11EdgeS005G010082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5fb896dd22ff60b7 : q11EdgeS005G010082P06AtanH4 = N3.frac (13291399195611753512771207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanH4_exact : hsum (-q11EdgeS005G010082P06AtanDown ^ 2) 4 2 = q11EdgeS005G010082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge8 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (-753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P06AtanH4 = N3.frac (13291399195611753512771207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5fb896dd22ff60b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-753868905463045444081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-753868905463045444081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH5) = N3.frac (-753868905463045444081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-753868905463045444081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291399195611753512771207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH5)) = N3.frac (13291399195611753512771207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291399195611753512771207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291399195611753512771207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH5)) = q11EdgeS005G010082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P06AtanDown ^ 2) 4 1 q11EdgeS005G010082P06AtanH5 q11EdgeS005G010082P06AtanH4 q11EdgeS005G010082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff535ccb6e4908c4 : q11EdgeS005G010082P06AtanH3 = N3.frac (144618522287813711255283250071413200814185464124255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanH3_exact : hsum (-q11EdgeS005G010082P06AtanDown ^ 2) 3 3 = q11EdgeS005G010082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge8 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (-753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P06AtanH3 = N3.frac (144618522287813711255283250071413200814185464124255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff535ccb6e4908c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P06AtanH4 = N3.frac (13291399195611753512771207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5fb896dd22ff60b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-753868905463045444081 : Int) * (13291399195611753512771207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10019972563668235268792623928402590250265375767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH4) = N3.frac (-10019972563668235268792623928402590250265375767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10019972563668235268792623928402590250265375767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144618522287813711255283250071413200814185464124255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH4)) = N3.frac (144618522287813711255283250071413200814185464124255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144618522287813711255283250071413200814185464124255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144618522287813711255283250071413200814185464124255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH4)) = q11EdgeS005G010082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P06AtanDown ^ 2) 3 2 q11EdgeS005G010082P06AtanH4 q11EdgeS005G010082P06AtanH3 q11EdgeS005G010082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b7c69e225ea3b15e : q11EdgeS005G010082P06AtanH2 = N3.frac (1223879898855886354575109641738747627558510872510601342779320668744594081493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanH2_exact : hsum (-q11EdgeS005G010082P06AtanDown ^ 2) 2 4 = q11EdgeS005G010082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge8 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (-753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P06AtanH2 = N3.frac (1223879898855886354575109641738747627558510872510601342779320668744594081493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7c69e225ea3b15e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P06AtanH3 = N3.frac (144618522287813711255283250071413200814185464124255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff535ccb6e4908c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-753868905463045444081 : Int) * (144618522287813711255283250071413200814185464124255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-109023407106797165223105255218980781987093604840519039790485750238284655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH3) = N3.frac (-109023407106797165223105255218980781987093604840519039790485750238284655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-109023407106797165223105255218980781987093604840519039790485750238284655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223879898855886354575109641738747627558510872510601342779320668744594081493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH3)) = N3.frac (1223879898855886354575109641738747627558510872510601342779320668744594081493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223879898855886354575109641738747627558510872510601342779320668744594081493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223879898855886354575109641738747627558510872510601342779320668744594081493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH3)) = q11EdgeS005G010082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P06AtanDown ^ 2) 2 3 q11EdgeS005G010082P06AtanH3 q11EdgeS005G010082P06AtanH2 q11EdgeS005G010082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_95d746b4786cea1e : q11EdgeS005G010082P06AtanH1 = N3.frac (2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanH1_exact : hsum (-q11EdgeS005G010082P06AtanDown ^ 2) 1 5 = q11EdgeS005G010082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge8 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (-753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P06AtanH1 = N3.frac (2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95d746b4786cea1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P06AtanH2 = N3.frac (1223879898855886354575109641738747627558510872510601342779320668744594081493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7c69e225ea3b15e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-753868905463045444081 : Int) * (1223879898855886354575109641738747627558510872510601342779320668744594081493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-922644999768709810195512906747631840187065623077777495945314303337960306726951138398010488492933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH2) = N3.frac (-922644999768709810195512906747631840187065623077777495945314303337960306726951138398010488492933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-922644999768709810195512906747631840187065623077777495945314303337960306726951138398010488492933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH2)) = N3.frac (2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH2)) = q11EdgeS005G010082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P06AtanDown ^ 2) 1 4 q11EdgeS005G010082P06AtanH2 q11EdgeS005G010082P06AtanH1 q11EdgeS005G010082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5fbeda5e9fd707ce : q11EdgeS005G010082P06AtanH0 = N3.frac (8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanH0_exact : hsum (-q11EdgeS005G010082P06AtanDown ^ 2) 0 6 = q11EdgeS005G010082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge8 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (-753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P06AtanH0 = N3.frac (8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fbeda5e9fd707ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P06AtanH1 = N3.frac (2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95d746b4786cea1e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-753868905463045444081 : Int) * (2466142381488882435356054557719085060525936657698856171792887742731325822969912884138123199923252347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1859148057849052065419096615791791010211644380539041625064639913034371638150960519477604907218859088921921163134440508107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH1) = N3.frac (-1859148057849052065419096615791791010211644380539041625064639913034371638150960519477604907218859088921921163134440508107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1859148057849052065419096615791791010211644380539041625064639913034371638150960519477604907218859088921921163134440508107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH1)) = N3.frac (8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P06AtanDown ^ 2)) * q11EdgeS005G010082P06AtanH1)) = q11EdgeS005G010082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P06AtanDown ^ 2) 0 5 q11EdgeS005G010082P06AtanH1 q11EdgeS005G010082P06AtanH0 q11EdgeS005G010082P06AtanH1_exact hBridge33
theorem q11EdgeS005G010082P06AtanP0_exact : (q11EdgeS005G010082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_77b9ac7a6efce1d4 : q11EdgeS005G010082P06AtanP1 = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanP1_exact : (q11EdgeS005G010082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P06AtanP1 = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_77b9ac7a6efce1d4
  have hBridge2 : q11EdgeS005G010082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge10 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (753868905463045444081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P06AtanP0 * (q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (753868905463045444081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (753868905463045444081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P06AtanP0 * (q11EdgeS005G010082P06AtanDown ^ 2)) = q11EdgeS005G010082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06AtanDown ^ 2) 0 q11EdgeS005G010082P06AtanP0 q11EdgeS005G010082P06AtanP1 q11EdgeS005G010082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32f0e598ff565e66 : q11EdgeS005G010082P06AtanP2 = N3.frac (568318326624050149003575485894170497934561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanP2_exact : (q11EdgeS005G010082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P06AtanP2 = N3.frac (568318326624050149003575485894170497934561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32f0e598ff565e66
  have hBridge2 : q11EdgeS005G010082P06AtanP1 = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_77b9ac7a6efce1d4
  have hBridge3 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge10 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (753868905463045444081 : Int) * (753868905463045444081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (568318326624050149003575485894170497934561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P06AtanP1 * (q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (568318326624050149003575485894170497934561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568318326624050149003575485894170497934561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (568318326624050149003575485894170497934561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P06AtanP1 * (q11EdgeS005G010082P06AtanDown ^ 2)) = q11EdgeS005G010082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06AtanDown ^ 2) 1 q11EdgeS005G010082P06AtanP1 q11EdgeS005G010082P06AtanP2 q11EdgeS005G010082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1e60c44f37b22d4 : q11EdgeS005G010082P06AtanP3 = N3.frac (428437514846662244425416399416056089683903792310942691522783441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanP3_exact : (q11EdgeS005G010082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P06AtanP3 = N3.frac (428437514846662244425416399416056089683903792310942691522783441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1e60c44f37b22d4
  have hBridge2 : q11EdgeS005G010082P06AtanP2 = N3.frac (568318326624050149003575485894170497934561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32f0e598ff565e66
  have hBridge3 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge10 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568318326624050149003575485894170497934561 : Int) * (753868905463045444081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (428437514846662244425416399416056089683903792310942691522783441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P06AtanP2 * (q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (428437514846662244425416399416056089683903792310942691522783441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (428437514846662244425416399416056089683903792310942691522783441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (428437514846662244425416399416056089683903792310942691522783441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P06AtanP2 * (q11EdgeS005G010082P06AtanDown ^ 2)) = q11EdgeS005G010082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06AtanDown ^ 2) 2 q11EdgeS005G010082P06AtanP2 q11EdgeS005G010082P06AtanP3 q11EdgeS005G010082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37493480ca5bccbc : q11EdgeS005G010082P06AtanP4 = N3.frac (322985720376760548432963764787407947099534109164085380804333987050710757567038262721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanP4_exact : (q11EdgeS005G010082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P06AtanP4 = N3.frac (322985720376760548432963764787407947099534109164085380804333987050710757567038262721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37493480ca5bccbc
  have hBridge2 : q11EdgeS005G010082P06AtanP3 = N3.frac (428437514846662244425416399416056089683903792310942691522783441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1e60c44f37b22d4
  have hBridge3 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge10 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (428437514846662244425416399416056089683903792310942691522783441 : Int) * (753868905463045444081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (322985720376760548432963764787407947099534109164085380804333987050710757567038262721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P06AtanP3 * (q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (322985720376760548432963764787407947099534109164085380804333987050710757567038262721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322985720376760548432963764787407947099534109164085380804333987050710757567038262721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (322985720376760548432963764787407947099534109164085380804333987050710757567038262721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P06AtanP3 * (q11EdgeS005G010082P06AtanDown ^ 2)) = q11EdgeS005G010082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06AtanDown ^ 2) 3 q11EdgeS005G010082P06AtanP3 q11EdgeS005G010082P06AtanP4 q11EdgeS005G010082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2dd48e7dbac4e195 : q11EdgeS005G010082P06AtanP5 = N3.frac (243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanP5_exact : (q11EdgeS005G010082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P06AtanP5 = N3.frac (243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2dd48e7dbac4e195
  have hBridge2 : q11EdgeS005G010082P06AtanP4 = N3.frac (322985720376760548432963764787407947099534109164085380804333987050710757567038262721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37493480ca5bccbc
  have hBridge3 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge10 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322985720376760548432963764787407947099534109164085380804333987050710757567038262721 : Int) * (753868905463045444081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P06AtanP4 * (q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P06AtanP4 * (q11EdgeS005G010082P06AtanDown ^ 2)) = q11EdgeS005G010082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06AtanDown ^ 2) 4 q11EdgeS005G010082P06AtanP4 q11EdgeS005G010082P06AtanP5 q11EdgeS005G010082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d2df05aadc567373 : q11EdgeS005G010082P06AtanP6 = N3.frac (183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanP6_exact : (q11EdgeS005G010082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P06AtanP6 = N3.frac (183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d2df05aadc567373
  have hBridge2 : q11EdgeS005G010082P06AtanP5 = N3.frac (243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2dd48e7dbac4e195
  have hBridge3 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27456673241 : Int) * (27456673241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (753868905463045444081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P06AtanDown ^ 2) = (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanDown) := pow_two q11EdgeS005G010082P06AtanDown
  have hBridge10 : (q11EdgeS005G010082P06AtanDown ^ 2) = N3.frac (753868905463045444081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243488891500621728418036638046303601993190648307291838839561928922946322282121265414895753994564192404401 : Int) * (753868905463045444081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P06AtanP5 * (q11EdgeS005G010082P06AtanDown ^ 2)) = N3.frac (183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P06AtanP5 * (q11EdgeS005G010082P06AtanDown ^ 2)) = q11EdgeS005G010082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P06AtanDown ^ 2) 5 q11EdgeS005G010082P06AtanP5 q11EdgeS005G010082P06AtanP6 q11EdgeS005G010082P06AtanP5_exact hBridge19
def q11EdgeS005G010082P06AtanSeries : QI := ⟨((3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Rat) / (45045 * 2 ^ 520)), ((3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G010082P06AtanShifted : QI := ⟨((3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Rat) / (45045 * 2 ^ 520)), ((3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G010082P06AtanPositive : QI := ⟨((3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Rat) / (45045 * 2 ^ 520)), ((3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G010082P06AtanValue : QI := ⟨((-6862742045 : Rat) / 274877906944), ((-13725484089 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_43d2306dcf7ccf43 : q11EdgeS005G010082P06AtanSeries.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16f9387657e6d8df : q11EdgeS005G010082P06AtanSeries.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanSeries_exact : atser q11EdgeS005G010082P06AtanRatio = q11EdgeS005G010082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P06AtanRatio q11EdgeS005G010082P06AtanDown q11EdgeS005G010082P06AtanUp q11EdgeS005G010082P06AtanH0 q11EdgeS005G010082P06AtanP6 q11EdgeS005G010082P06AtanSeries
    q11EdgeS005G010082P06AtanDown_exact q11EdgeS005G010082P06AtanUp_exact q11EdgeS005G010082P06AtanH0_exact q11EdgeS005G010082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P06AtanDown = N3.frac (27456673241) (1099511627776) := by simp only [q11EdgeS005G010082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P06AtanUp = N3.frac (13728336621) (549755813888) := by simp only [q11EdgeS005G010082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P06AtanH0 = N3.frac (8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fbeda5e9fd707ce
  have hBridge7 : q11EdgeS005G010082P06AtanP6 = N3.frac (183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d2df05aadc567373
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27456673241 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27456673241 : Int) * (8945636679513289211092340834374644353542218927772720430333170030500309638650203778872243544208458726836482569722435624039733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (245617423242100620786093074967225910590794385997940964769302754291141005497741429454558610477903389250984179554660914995916873381884653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanH0) = N3.frac (245617423242100620786093074967225910590794385997940964769302754291141005497741429454558610477903389250984179554660914995916873381884653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27456673241 : Int) * (183558704127983931115408477296775788406441363121145042544963262502761410442226497267592419463765554800849405182861988183800481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5039911359783452640734423221378939805115816606843907330924099348887627906696498243988264399985219277598000947355053462762212856355628921 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanP6) = N3.frac (5039911359783452640734423221378939805115816606843907330924099348887627906696498243988264399985219277598000947355053462762212856355628921) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5039911359783452640734423221378939805115816606843907330924099348887627906696498243988264399985219277598000947355053462762212856355628921 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5039911359783452640734423221378939805115816606843907330924099348887627906696498243988264399985219277598000947355053462762212856355628921 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanP6) / (13 : Rat)) = N3.frac (5039911359783452640734423221378939805115816606843907330924099348887627906696498243988264399985219277598000947355053462762212856355628921) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((245617423242100620786093074967225910590794385997940964769302754291141005497741429454558610477903389250984179554660914995916873381884653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5039911359783452640734423221378939805115816606843907330924099348887627906696498243988264399985219277598000947355053462762212856355628921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanH0) - ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanP6) / (13 : Rat))) = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((245617423242100620786093074967225910590794385997940964769302754291141005497741429454558610477903389250984179554660914995916873381884653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5039911359783452640734423221378939805115816606843907330924099348887627906696498243988264399985219277598000947355053462762212856355628921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3860132181159666911282279089609159880347164800329551788733173205961789342724188503572266356163120590434613858959746563938218604998888669216546841129173437531329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanH0) + ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanP6) / (13 : Rat))) = N3.frac (3860132181159666911282279089609159880347164800329551788733173205961789342724188503572266356163120590434613858959746563938218604998888669216546841129173437531329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((13728336621 : Int) * 1099511627776 - (27456673241 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082P06AtanUp - q11EdgeS005G010082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3860132181159666911282279089609159880347164800329551788733173205961789342724188503572266356163120590434613858959746563938218604998888669216546841129173437531329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanH0) + ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P06AtanUp - q11EdgeS005G010082P06AtanDown)) = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082P06AtanSeries.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43d2306dcf7ccf43
  have hBridge52 : q11EdgeS005G010082P06AtanSeries.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16f9387657e6d8df
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanH0) - ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanP6) / (13 : Rat))) = q11EdgeS005G010082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanH0) + ((q11EdgeS005G010082P06AtanDown * q11EdgeS005G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P06AtanUp - q11EdgeS005G010082P06AtanDown)) = q11EdgeS005G010082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_68ed41546ee0a2c9 : q11EdgeS005G010082P06AtanShifted.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7967a7732b79cc28 : q11EdgeS005G010082P06AtanShifted.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanShifted_exact : atanS q11EdgeS005G010082P06AtanReduced = q11EdgeS005G010082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P06AtanReduced q11EdgeS005G010082P06AtanRatio q11EdgeS005G010082P06AtanIndex q11EdgeS005G010082P06AtanSeries q11EdgeS005G010082P06AtanShifted
    q11EdgeS005G010082P06AtanIndex_exact q11EdgeS005G010082P06AtanRatio_exact q11EdgeS005G010082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P06AtanSeries.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43d2306dcf7ccf43
  have hBridge5 : q11EdgeS005G010082P06AtanSeries.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16f9387657e6d8df
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G010082P06AtanSeries.lo) = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G010082P06AtanSeries.hi) = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G010082P06AtanShifted.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ed41546ee0a2c9
  have hBridge17 : q11EdgeS005G010082P06AtanShifted.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7967a7732b79cc28
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G010082P06AtanSeries.lo) = q11EdgeS005G010082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G010082P06AtanSeries.hi) = q11EdgeS005G010082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G010082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5ab96d07da732e20 : q11EdgeS005G010082P06AtanPositive.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0848e4006345453b : q11EdgeS005G010082P06AtanPositive.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P06AtanPositive_exact : atanP q11EdgeS005G010082P06AtanMagnitude = q11EdgeS005G010082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P06AtanMagnitude q11EdgeS005G010082P06AtanReduced q11EdgeS005G010082P06AtanShifted q11EdgeS005G010082P06AtanPositive
    q11EdgeS005G010082P06AtanReduced_exact q11EdgeS005G010082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P06AtanMagnitude = N3.frac (323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (323358144131524003719 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P06AtanShifted.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ed41546ee0a2c9
  have hBridge10 : q11EdgeS005G010082P06AtanShifted.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7967a7732b79cc28
  have hBridge11 : q11EdgeS005G010082P06AtanPositive.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ab96d07da732e20
  have hBridge12 : q11EdgeS005G010082P06AtanPositive.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0848e4006345453b
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P06AtanShifted.lo = q11EdgeS005G010082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P06AtanShifted.hi = q11EdgeS005G010082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P06AtanValue_exact : atanI q11EdgeS005G010082P06AtanArgument = q11EdgeS005G010082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P06AtanArgument q11EdgeS005G010082P06AtanMagnitude q11EdgeS005G010082P06AtanPositive q11EdgeS005G010082P06AtanValue
    q11EdgeS005G010082P06AtanMagnitude_exact q11EdgeS005G010082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P06AtanArgument = N3.frac (-323358144131524003719) (12948984616150000000000) := by simp only [q11EdgeS005G010082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-323358144131524003719 : Int) * 1 < (0 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P06AtanPositive.lo = N3.frac (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ab96d07da732e20
  have hBridge10 : q11EdgeS005G010082P06AtanPositive.hi = N3.frac (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0848e4006345453b
  have hBridge11 : (-q11EdgeS005G010082P06AtanPositive.hi) = N3.frac (-3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-27450968180 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39570539135445872096281854127134344795725784325727147754748057521651534394937776099096652022285828909054425316848527291776113703446317172130442437023578116325376 rfl
  have hInt14 : (-3860132181300286074731262959671743927563197976571997392069516831452240067970513373547402698521439778847108854800640968050582366327214123281020381940795278509249 : Int) * 1099511627776 < ((-27450968180 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115041866164845785209398006620176333940225072221750448328338745737854861953135932334833697484511781305421730856466100333364966271277300938138256115163060758380543 rfl
  have hBridge15 : (rdn (-q11EdgeS005G010082P06AtanPositive.hi)) = N3.frac (-27450968180) 1099511627776 := root129_rdn_cert (-27450968180 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G010082P06AtanPositive.lo) = N3.frac (-3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-27450968178 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39570539173848059217564699266605692799491906665271869040837509891262654318334866136669594751159197931969350676735392024396431962048336560413970549961280408518655 rfl
  have hInt19 : (-3860132181159666911247352503885860553546875247405395735883720596876361064920884495084475094769713857603775186667848994344464458433718148719604706034628929108799 : Int) * 1099511627776 ≤ (-27450968178 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115041866126443598088115161480704985936458949882205727042249293368243742029738842297260754755638412282506805496579235600744648012675281549854728002225358466187264 rfl
  have hBridge20 : (rup (-q11EdgeS005G010082P06AtanPositive.lo)) = N3.frac (-27450968178) 1099511627776 := root129_rup_cert (-27450968178 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G010082P06AtanValue.lo = N3.frac (-6862742045) (274877906944) := by simp only [q11EdgeS005G010082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G010082P06AtanValue.hi = N3.frac (-13725484089) (549755813888) := by simp only [q11EdgeS005G010082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-27450968180 : Int) * 274877906944 = (-6862742045 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G010082P06AtanPositive.hi)) = q11EdgeS005G010082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-27450968178 : Int) * 549755813888 = (-13725484089 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G010082P06AtanPositive.lo)) = q11EdgeS005G010082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G010082P06 : EV := ⟨⟨((-3992528695 : Rat) / 1099511627776), ((-998132173 : Rat) / 274877906944)⟩, ⟨((281843194511 : Rat) / 2199023255552), ((281843194523 : Rat) / 2199023255552)⟩, ⟨((-6862742045 : Rat) / 274877906944), ((-13725484089 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G010082P06AtU_exact : edge q11EdgeS005G010082P06U q11EdgeS005G010082Y = q11EdgeS005G010082P06 := by
  refine q11Edge082_exact q11EdgeS005G010082P06U q11EdgeS005G010082Y q11EdgeS005G010082P06LogArgument q11EdgeS005G010082P06AtanArgument q11EdgeS005G010082P06LogValue q11EdgeS005G010082P06AtanValue q11EdgeS005G010082P06
    q11EdgeS005G010082P06LogArgument_exact q11EdgeS005G010082P06AtanArgument_exact q11EdgeS005G010082P06LogValue_exact q11EdgeS005G010082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P06U = N3.frac (-323358144131524003719) (11394851455513409845000) := by simp only [q11EdgeS005G010082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-323358144131524003719 : Int) * 1 < (0 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G010082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P06LogValue.lo = N3.frac (281843194511) (1099511627776) := by simp only [q11EdgeS005G010082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P06LogValue.hi = N3.frac (281843194523) (1099511627776) := by simp only [q11EdgeS005G010082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (281843194511 : Int) * (2199023255552 : Int) = (281843194511 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.lo) = N3.frac (281843194511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (281843194523 : Int) * (2199023255552 : Int) = (281843194523 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.hi) = N3.frac (281843194523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P06AtanValue.lo = N3.frac (-6862742045) (274877906944) := by simp only [q11EdgeS005G010082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P06AtanValue.hi = N3.frac (-13725484089) (549755813888) := by simp only [q11EdgeS005G010082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((281843194523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1917180061029 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1917180061029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-323358144131524003719 : Int) * (-1917180061029 : Int) * (25057543344234544216944347709440000 : Int) = (619935786500299367652770842966851 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.hi) - (1 : Rat))) = N3.frac (619935786500299367652770842966851) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (-6862742045 : Int) * (4894051434420809417371942912 : Int) = (-138852408070798110979296875 : Int) * 2278970291102681969 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P06AtanValue.lo) = N3.frac (-138852408070798110979296875) (4894051434420809417371942912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((619935786500299367652770842966851 : Int) * 4894051434420809417371942912 + (-138852408070798110979296875 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (-90988542822186960561229157033149 : Int) * 25057543344234544216944347709440000 * 4894051434420809417371942912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P06AtanValue.lo)) = N3.frac (-90988542822186960561229157033149) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((281843194511 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1917180061041 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1917180061041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-323358144131524003719 : Int) * (-1917180061041 : Int) * (25057543344234544216944347709440000 : Int) = (619935786504179665382349131011479 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.lo) - (1 : Rat))) = N3.frac (619935786504179665382349131011479) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (-13725484089 : Int) * (9788102868841618834743885824 : Int) = (-277704816121363433495859375 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P06AtanValue.hi) = N3.frac (-277704816121363433495859375) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((619935786504179665382349131011479 : Int) * 9788102868841618834743885824 + (-277704816121363433495859375 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (-90988542766510724367050868988521 : Int) * 25057543344234544216944347709440000 * 9788102868841618834743885824 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P06AtanValue.hi)) = N3.frac (-90988542766510724367050868988521) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt79 : (-3992528695 : Int) * 25057543344234544216944347709440000 ≤ (-90988542822186960561229157033149 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-90988542822186960561229157033149 : Int) * 1099511627776 < ((-3992528695 : Int)+1) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P06AtanValue.lo))) = N3.frac (-3992528695) 1099511627776 := root129_rdn_cert (-3992528695 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt83 : ((-3992528692 : Int)-1) * 25057543344234544216944347709440000 < (-90988542766510724367050868988521 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-90988542766510724367050868988521 : Int) * 1099511627776 ≤ (-3992528692 : Int) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P06AtanValue.hi))) = N3.frac (-3992528692) 1099511627776 := root129_rup_cert (-3992528692 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P06.g.lo = N3.frac (-3992528695) (1099511627776) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-3992528695 : Int) * 1099511627776 = (-3992528695 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P06AtanValue.lo))) = q11EdgeS005G010082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P06.g.hi = N3.frac (-998132173) (274877906944) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-3992528692 : Int) * 274877906944 = (-998132173 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P06AtanValue.hi))) = q11EdgeS005G010082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P06.l.lo = N3.frac (281843194511) (2199023255552) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (281843194511 : Int) * 2199023255552 = (281843194511 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.lo) = q11EdgeS005G010082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P06.l.hi = N3.frac (281843194523) (2199023255552) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (281843194523 : Int) * 2199023255552 = (281843194523 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P06LogValue.hi) = q11EdgeS005G010082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P06.a.lo = N3.frac (-6862742045) (274877906944) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-6862742045 : Int) * 274877906944 = (-6862742045 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P06AtanValue.lo = q11EdgeS005G010082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P06.a.hi = N3.frac (-13725484089) (549755813888) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-13725484089 : Int) * 549755813888 = (-13725484089 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P06AtanValue.hi = q11EdgeS005G010082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P06_exact : edge (q11EdgeS005G010082X - pinnedEdge 6) q11EdgeS005G010082Y = q11EdgeS005G010082P06 := by
  rw [q11EdgeS005G010082P06U_exact]
  exact q11EdgeS005G010082P06AtU_exact

end Li2Lean.P0.Q11Data
end
