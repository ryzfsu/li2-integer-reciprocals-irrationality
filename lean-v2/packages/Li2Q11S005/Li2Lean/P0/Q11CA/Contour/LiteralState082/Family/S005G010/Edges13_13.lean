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

def q11EdgeS005G010082F04U : Rat := ((62348324861192230143781 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082F04LogArgument : Rat := ((4054989815586050487066928506107060063932975961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082F04AtanArgument : Rat := ((62348324861192230143781 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082F04U_exact : q11EdgeS005G010082X + frequencyEdge 4 = q11EdgeS005G010082F04U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 2 + (9 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (62348324861192230143781 : Int) * 11394851455513409845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X + frequencyEdge 4) = N3.frac (62348324861192230143781) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082F04U = N3.frac (62348324861192230143781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62348324861192230143781 : Int) * 11394851455513409845000 = (62348324861192230143781 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X + frequencyEdge 4) = q11EdgeS005G010082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082F04LogArgument_exact : q11EdgeS005G010082F04U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082F04LogArgument := by
  have hBridge1 : q11EdgeS005G010082F04U = N3.frac (62348324861192230143781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62348324861192230143781 : Int) * (62348324861192230143781 : Int) * (129842639693216074863882738618942924025000000 : Int) = (3887313612996761124226106006107060063932975961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F04U * q11EdgeS005G010082F04U) = N3.frac (3887313612996761124226106006107060063932975961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04U ^ 2) = (q11EdgeS005G010082F04U * q11EdgeS005G010082F04U) := pow_two q11EdgeS005G010082F04U
  have hBridge8 : (q11EdgeS005G010082F04U ^ 2) = N3.frac (3887313612996761124226106006107060063932975961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3887313612996761124226106006107060063932975961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (4054989815586050487066928506107060063932975961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082F04U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (4054989815586050487066928506107060063932975961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082F04LogArgument = N3.frac (4054989815586050487066928506107060063932975961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4054989815586050487066928506107060063932975961 : Int) * 129842639693216074863882738618942924025000000 = (4054989815586050487066928506107060063932975961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082F04U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082F04AtanArgument_exact : q11EdgeS005G010082F04U / q11EdgeS005G010082Y = q11EdgeS005G010082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G010082F04U = N3.frac (62348324861192230143781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62348324861192230143781 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (62348324861192230143781 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F04U / q11EdgeS005G010082Y) = N3.frac (62348324861192230143781) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082F04AtanArgument = N3.frac (62348324861192230143781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62348324861192230143781 : Int) * 12948984616150000000000 = (62348324861192230143781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F04U / q11EdgeS005G010082Y) = q11EdgeS005G010082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082F04LogK : Int := 5
def q11EdgeS005G010082F04LogDown : Rat := ((1073055734831 : Rat) / 1099511627776)
def q11EdgeS005G010082F04LogUp : Rat := ((67065983427 : Rat) / 68719476736)
def q11EdgeS005G010082F04LogY : Rat := ((-26455892945 : Rat) / 2172567362607)
theorem q11EdgeS005G010082F04LogK_exact : logRed q11EdgeS005G010082F04LogArgument = q11EdgeS005G010082F04LogK := by
  have hBridge1 : q11EdgeS005G010082F04LogArgument = N3.frac (4054989815586050487066928506107060063932975961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-39007784013089978601466653364350680799830359 : Int) * 4054989815586050487066928506107060063932975961 + (1218214349888363334600124960459469171528135313 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082F04LogArgument.num = (4054989815586050487066928506107060063932975961 : Int) ∧ q11EdgeS005G010082F04LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-39007784013089978601466653364350680799830359) (1218214349888363334600124960459469171528135313) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 4054989815586050487066928506107060063932975961 := by decide +kernel
  have hInt6 : (4054989815586050487066928506107060063932975961 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4054989815586050487066928506107060063932975961 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 129842639693216074863882738618942924025000000 := by decide +kernel
  have hInt9 : (129842639693216074863882738618942924025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 129842639693216074863882738618942924025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4154964470182914395644247635806173568800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4054989815586050487066928506107060063932975961 : Int) * 1 * (4154964470182914395644247635806173568800000000 : Int) = (4054989815586050487066928506107060063932975961 : Int) * 129842639693216074863882738618942924025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F04LogArgument / pow2z (5 : Int)) = N3.frac (4054989815586050487066928506107060063932975961) (4154964470182914395644247635806173568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4154964470182914395644247635806173568800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4054989815586050487066928506107060063932975961 : Int) * 3 ≤ (4 : Int) * 4154964470182914395644247635806173568800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4154964470182914395644247635806173568800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4154964470182914395644247635806173568800000000 ≤ (4054989815586050487066928506107060063932975961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 146 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4054989815586050487066928506107060063932975961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G010082F04LogDown_exact : rdn (q11EdgeS005G010082F04LogArgument / pow2z q11EdgeS005G010082F04LogK) = q11EdgeS005G010082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogArgument = N3.frac (4054989815586050487066928506107060063932975961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154964470182914395644247635806173568800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4054989815586050487066928506107060063932975961 : Int) * 1 * (4154964470182914395644247635806173568800000000 : Int) = (4054989815586050487066928506107060063932975961 : Int) * 129842639693216074863882738618942924025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F04LogArgument / pow2z q11EdgeS005G010082F04LogK) = N3.frac (4054989815586050487066928506107060063932975961) (4154964470182914395644247635806173568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4154964470182914395644247635806173568800000000 : Nat) := by decide +kernel
  have hInt17 : (1073055734831 : Int) * 4154964470182914395644247635806173568800000000 ≤ (4054989815586050487066928506107060063932975961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4054989815586050487066928506107060063932975961 : Int) * 1099511627776 < ((1073055734831 : Int)+1) * 4154964470182914395644247635806173568800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082F04LogArgument / pow2z q11EdgeS005G010082F04LogK)) = N3.frac (1073055734831) 1099511627776 := root129_rdn_cert (1073055734831 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F04LogDown = N3.frac (1073055734831) (1099511627776) := by simp only [q11EdgeS005G010082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1073055734831 : Int) * 1099511627776 = (1073055734831 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082F04LogArgument / pow2z q11EdgeS005G010082F04LogK)) = q11EdgeS005G010082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F04LogUp_exact : rup (q11EdgeS005G010082F04LogArgument / pow2z q11EdgeS005G010082F04LogK) = q11EdgeS005G010082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogArgument = N3.frac (4054989815586050487066928506107060063932975961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154964470182914395644247635806173568800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4054989815586050487066928506107060063932975961 : Int) * 1 * (4154964470182914395644247635806173568800000000 : Int) = (4054989815586050487066928506107060063932975961 : Int) * 129842639693216074863882738618942924025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F04LogArgument / pow2z q11EdgeS005G010082F04LogK) = N3.frac (4054989815586050487066928506107060063932975961) (4154964470182914395644247635806173568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4154964470182914395644247635806173568800000000 : Nat) := by decide +kernel
  have hInt17 : ((1073055734832 : Int)-1) * 4154964470182914395644247635806173568800000000 < (4054989815586050487066928506107060063932975961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4054989815586050487066928506107060063932975961 : Int) * 1099511627776 ≤ (1073055734832 : Int) * 4154964470182914395644247635806173568800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082F04LogArgument / pow2z q11EdgeS005G010082F04LogK)) = N3.frac (1073055734832) 1099511627776 := root129_rup_cert (1073055734832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F04LogUp = N3.frac (67065983427) (68719476736) := by simp only [q11EdgeS005G010082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1073055734832 : Int) * 68719476736 = (67065983427 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082F04LogArgument / pow2z q11EdgeS005G010082F04LogK)) = q11EdgeS005G010082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F04LogY_exact : logCoordinate q11EdgeS005G010082F04LogDown = q11EdgeS005G010082F04LogY := by
  have hBridge1 : q11EdgeS005G010082F04LogDown = N3.frac (1073055734831) (1099511627776) := by simp only [q11EdgeS005G010082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1073055734831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-26455892945 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082F04LogDown - (1 : Rat)) = N3.frac (-26455892945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1073055734831 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2172567362607 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F04LogDown + (1 : Rat)) = N3.frac (2172567362607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-26455892945 : Int) * 1099511627776 * (2172567362607 : Int) = (-26455892945 : Int) * 1099511627776 * (2172567362607 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082F04LogDown - (1 : Rat)) / (q11EdgeS005G010082F04LogDown + (1 : Rat))) = N3.frac (-26455892945) (2172567362607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082F04LogDown = ((q11EdgeS005G010082F04LogDown - (1 : Rat)) / (q11EdgeS005G010082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082F04LogDown = N3.frac (-26455892945) (2172567362607) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-26455892945 : Int) * 2172567362607 = (-26455892945 : Int) * 2172567362607 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082F04LogDown = q11EdgeS005G010082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082F04LogH0 : Rat := ((180403393930553016642212819710951590793305073499576102080740695098413395880697676259484453173058313279358883159563919197765148 : Rat) / 180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173)
def q11EdgeS005G010082F04LogH1 : Rat := ((12740724388962032196706760744837800109846878644028442116140928540442406245170349773472984782472373199 : Rat) / 38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477)
def q11EdgeS005G010082F04LogH2 : Rat := ((8097971315177346338541075233287453957560704080195946244359423894496687921248 : Rat) / 40485567925548689656648640441459582035093424090711223093374499039949118336865)
def q11EdgeS005G010082F04LogH3 : Rat := ((245095750297815003653821660322946842761694507345911 : Rat) / 1715472377373408620065015902006476811231175679579277)
def q11EdgeS005G010082F04LogH4 : Rat := ((5769648624906683305239796 : Rat) / 51920538395716494040200939)
def q11EdgeS005G010082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F04LogP1 : Rat := ((699914271517300773025 : Rat) / 4720048945065135821836449)
def q11EdgeS005G010082F04LogP2 : Rat := ((489879987473593828146658769322262567650625 : Rat) / 22278862043810501559285920805278919626378904929601)
def q11EdgeS005G010082F04LogP3 : Rat := ((342873994563484852186935357691084153549076961157064670624390625 : Rat) / 105157319287139453653632832315479433857385517118730449593180516986880826849)
def q11EdgeS005G010082F04LogP4 : Rat := ((239982402127128445975821978076658930870256975772407544721692931670023654732062890625 : Rat) / 496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201)
def q11EdgeS005G010082F04LogP5 : Rat := ((167967108161781037721290272838062377434535574428863258126248725505551430894129239230881441948228525390625 : Rat) / 2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249)
def q11EdgeS005G010082F04LogP6 : Rat := ((117562576147920639973183500066853672594162645289998637654031588977625714954714133786494907517013314462129565323301152587890625 : Rat) / 11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801)
theorem q11EdgeS005G010082F04LogH6_exact : hsum (q11EdgeS005G010082F04LogY ^ 2) 6 0 = q11EdgeS005G010082F04LogH6 := by
  have hBridge1 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge8 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082F04LogH5_exact : hsum (q11EdgeS005G010082F04LogY ^ 2) 5 1 = q11EdgeS005G010082F04LogH5 := by
  have hBridge1 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge8 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (699914271517300773025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4720048945065135821836449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH6)) = q11EdgeS005G010082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 5 0 q11EdgeS005G010082F04LogH6 q11EdgeS005G010082F04LogH5 q11EdgeS005G010082F04LogH6_exact hBridge32
theorem q11EdgeS005G010082F04LogH4_exact : hsum (q11EdgeS005G010082F04LogY ^ 2) 4 2 = q11EdgeS005G010082F04LogH4 := by
  have hBridge1 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge8 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogH4 = N3.frac (5769648624906683305239796) (51920538395716494040200939) := by simp only [q11EdgeS005G010082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51920538395716494040200939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (699914271517300773025 : Int) * (1 : Int) * (51920538395716494040200939 : Int) = (699914271517300773025 : Int) * 4720048945065135821836449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH5) = N3.frac (699914271517300773025) (51920538395716494040200939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51920538395716494040200939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51920538395716494040200939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51920538395716494040200939 + (699914271517300773025 : Int) * 9) * (51920538395716494040200939 : Int) = (5769648624906683305239796 : Int) * 9 * 51920538395716494040200939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH5)) = N3.frac (5769648624906683305239796) (51920538395716494040200939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51920538395716494040200939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51920538395716494040200939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5769648624906683305239796 : Int) * 51920538395716494040200939 = (5769648624906683305239796 : Int) * 51920538395716494040200939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH5)) = q11EdgeS005G010082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 4 1 q11EdgeS005G010082F04LogH5 q11EdgeS005G010082F04LogH4 q11EdgeS005G010082F04LogH5_exact hBridge32
theorem q11EdgeS005G010082F04LogH3_exact : hsum (q11EdgeS005G010082F04LogY ^ 2) 3 3 = q11EdgeS005G010082F04LogH3 := by
  have hBridge1 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge8 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogH3 = N3.frac (245095750297815003653821660322946842761694507345911) (1715472377373408620065015902006476811231175679579277) := by simp only [q11EdgeS005G010082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F04LogH4 = N3.frac (5769648624906683305239796) (51920538395716494040200939) := by simp only [q11EdgeS005G010082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51920538395716494040200939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (245067482481915517152145128858068115890167954225611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (699914271517300773025 : Int) * (5769648624906683305239796 : Int) * (245067482481915517152145128858068115890167954225611 : Int) = (4038259414212357382361637839818124503793302900 : Int) * 4720048945065135821836449 * 51920538395716494040200939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH4) = N3.frac (4038259414212357382361637839818124503793302900) (245067482481915517152145128858068115890167954225611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (245067482481915517152145128858068115890167954225611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1715472377373408620065015902006476811231175679579277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 245067482481915517152145128858068115890167954225611 + (4038259414212357382361637839818124503793302900 : Int) * 7) * (1715472377373408620065015902006476811231175679579277 : Int) = (245095750297815003653821660322946842761694507345911 : Int) * 7 * 245067482481915517152145128858068115890167954225611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH4)) = N3.frac (245095750297815003653821660322946842761694507345911) (1715472377373408620065015902006476811231175679579277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1715472377373408620065015902006476811231175679579277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1715472377373408620065015902006476811231175679579277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (245095750297815003653821660322946842761694507345911 : Int) * 1715472377373408620065015902006476811231175679579277 = (245095750297815003653821660322946842761694507345911 : Int) * 1715472377373408620065015902006476811231175679579277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH4)) = q11EdgeS005G010082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 3 2 q11EdgeS005G010082F04LogH4 q11EdgeS005G010082F04LogH3 q11EdgeS005G010082F04LogH4_exact hBridge32
theorem q11EdgeS005G010082F04LogH2_exact : hsum (q11EdgeS005G010082F04LogY ^ 2) 2 4 = q11EdgeS005G010082F04LogH2 := by
  have hBridge1 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge8 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogH2 = N3.frac (8097971315177346338541075233287453957560704080195946244359423894496687921248) (40485567925548689656648640441459582035093424090711223093374499039949118336865) := by simp only [q11EdgeS005G010082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F04LogH3 = N3.frac (245095750297815003653821660322946842761694507345911) (1715472377373408620065015902006476811231175679579277) := by simp only [q11EdgeS005G010082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1715472377373408620065015902006476811231175679579277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8097113585109737931329728088291916407018684818142244618674899807989823667373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (699914271517300773025 : Int) * (245095750297815003653821660322946842761694507345911 : Int) * (8097113585109737931329728088291916407018684818142244618674899807989823667373 : Int) = (171546013521681442269428999107510108403852410740325136904817301372850775 : Int) * 4720048945065135821836449 * 1715472377373408620065015902006476811231175679579277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH3) = N3.frac (171546013521681442269428999107510108403852410740325136904817301372850775) (8097113585109737931329728088291916407018684818142244618674899807989823667373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8097113585109737931329728088291916407018684818142244618674899807989823667373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40485567925548689656648640441459582035093424090711223093374499039949118336865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8097113585109737931329728088291916407018684818142244618674899807989823667373 + (171546013521681442269428999107510108403852410740325136904817301372850775 : Int) * 5) * (40485567925548689656648640441459582035093424090711223093374499039949118336865 : Int) = (8097971315177346338541075233287453957560704080195946244359423894496687921248 : Int) * 5 * 8097113585109737931329728088291916407018684818142244618674899807989823667373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH3)) = N3.frac (8097971315177346338541075233287453957560704080195946244359423894496687921248) (40485567925548689656648640441459582035093424090711223093374499039949118336865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40485567925548689656648640441459582035093424090711223093374499039949118336865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40485567925548689656648640441459582035093424090711223093374499039949118336865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8097971315177346338541075233287453957560704080195946244359423894496687921248 : Int) * 40485567925548689656648640441459582035093424090711223093374499039949118336865 = (8097971315177346338541075233287453957560704080195946244359423894496687921248 : Int) * 40485567925548689656648640441459582035093424090711223093374499039949118336865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH3)) = q11EdgeS005G010082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 2 3 q11EdgeS005G010082F04LogH3 q11EdgeS005G010082F04LogH2 q11EdgeS005G010082F04LogH3_exact hBridge32
theorem q11EdgeS005G010082F04LogH1_exact : hsum (q11EdgeS005G010082F04LogY ^ 2) 1 5 = q11EdgeS005G010082F04LogH1 := by
  have hBridge1 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge8 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogH1 = N3.frac (12740724388962032196706760744837800109846878644028442116140928540442406245170349773472984782472373199) (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477) := by simp only [q11EdgeS005G010082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F04LogH2 = N3.frac (8097971315177346338541075233287453957560704080195946244359423894496687921248) (40485567925548689656648640441459582035093424090711223093374499039949118336865) := by simp only [q11EdgeS005G010082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40485567925548689656648640441459582035093424090711223093374499039949118336865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (699914271517300773025 : Int) * (8097971315177346338541075233287453957560704080195946244359423894496687921248 : Int) * (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 : Int) = (1133577138766070083906002610271598967809289455763463803364929724555021152976318407034354144547040 : Int) * 4720048945065135821836449 * 40485567925548689656648640441459582035093424090711223093374499039949118336865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH2) = N3.frac (1133577138766070083906002610271598967809289455763463803364929724555021152976318407034354144547040) (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 + (1133577138766070083906002610271598967809289455763463803364929724555021152976318407034354144547040 : Int) * 3) * (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 : Int) = (12740724388962032196706760744837800109846878644028442116140928540442406245170349773472984782472373199 : Int) * 3 * 38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH2)) = N3.frac (12740724388962032196706760744837800109846878644028442116140928540442406245170349773472984782472373199) (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12740724388962032196706760744837800109846878644028442116140928540442406245170349773472984782472373199 : Int) * 38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 = (12740724388962032196706760744837800109846878644028442116140928540442406245170349773472984782472373199 : Int) * 38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH2)) = q11EdgeS005G010082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 1 4 q11EdgeS005G010082F04LogH2 q11EdgeS005G010082F04LogH1 q11EdgeS005G010082F04LogH2_exact hBridge32
theorem q11EdgeS005G010082F04LogH0_exact : hsum (q11EdgeS005G010082F04LogY ^ 2) 0 6 = q11EdgeS005G010082F04LogH0 := by
  have hBridge1 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge8 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F04LogH0 = N3.frac (180403393930553016642212819710951590793305073499576102080740695098413395880697676259484453173058313279358883159563919197765148) (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173) := by simp only [q11EdgeS005G010082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F04LogH1 = N3.frac (12740724388962032196706760744837800109846878644028442116140928540442406245170349773472984782472373199) (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477) := by simp only [q11EdgeS005G010082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (699914271517300773025 : Int) * (12740724388962032196706760744837800109846878644028442116140928540442406245170349773472984782472373199 : Int) * (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 : Int) = (8917414829303067786945071080225912069675516762824855803923752239413009948386394358633068892845453332145043055548992156975 : Int) * 4720048945065135821836449 * 38218772435469798379868564226682585532637208063718035957012690832153553672052120365197851284983478477 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH1) = N3.frac (8917414829303067786945071080225912069675516762824855803923752239413009948386394358633068892845453332145043055548992156975) (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 + (8917414829303067786945071080225912069675516762824855803923752239413009948386394358633068892845453332145043055548992156975 : Int) * 1) * (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 : Int) = (180403393930553016642212819710951590793305073499576102080740695098413395880697676259484453173058313279358883159563919197765148 : Int) * 1 * 180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH1)) = N3.frac (180403393930553016642212819710951590793305073499576102080740695098413395880697676259484453173058313279358883159563919197765148) (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (180403393930553016642212819710951590793305073499576102080740695098413395880697676259484453173058313279358883159563919197765148 : Int) * 180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 = (180403393930553016642212819710951590793305073499576102080740695098413395880697676259484453173058313279358883159563919197765148 : Int) * 180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F04LogY ^ 2) * q11EdgeS005G010082F04LogH1)) = q11EdgeS005G010082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 0 5 q11EdgeS005G010082F04LogH1 q11EdgeS005G010082F04LogH0 q11EdgeS005G010082F04LogH1_exact hBridge32
theorem q11EdgeS005G010082F04LogP0_exact : (q11EdgeS005G010082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F04LogP0 := by
  have hBridge1 : q11EdgeS005G010082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082F04LogP1_exact : (q11EdgeS005G010082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F04LogP1 := by
  have hBridge1 : q11EdgeS005G010082F04LogP1 = N3.frac (699914271517300773025) (4720048945065135821836449) := by simp only [q11EdgeS005G010082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge10 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (699914271517300773025 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 1 * 4720048945065135821836449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F04LogP0 * (q11EdgeS005G010082F04LogY ^ 2)) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (699914271517300773025 : Int) * 4720048945065135821836449 = (699914271517300773025 : Int) * 4720048945065135821836449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F04LogP0 * (q11EdgeS005G010082F04LogY ^ 2)) = q11EdgeS005G010082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 0 q11EdgeS005G010082F04LogP0 q11EdgeS005G010082F04LogP1 q11EdgeS005G010082F04LogP0_exact hBridge19
theorem q11EdgeS005G010082F04LogP2_exact : (q11EdgeS005G010082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F04LogP2 := by
  have hBridge1 : q11EdgeS005G010082F04LogP2 = N3.frac (489879987473593828146658769322262567650625) (22278862043810501559285920805278919626378904929601) := by simp only [q11EdgeS005G010082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F04LogP1 = N3.frac (699914271517300773025) (4720048945065135821836449) := by simp only [q11EdgeS005G010082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge10 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge9.trans hBridge8
  have hInt11 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22278862043810501559285920805278919626378904929601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (699914271517300773025 : Int) * (699914271517300773025 : Int) * (22278862043810501559285920805278919626378904929601 : Int) = (489879987473593828146658769322262567650625 : Int) * 4720048945065135821836449 * 4720048945065135821836449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F04LogP1 * (q11EdgeS005G010082F04LogY ^ 2)) = N3.frac (489879987473593828146658769322262567650625) (22278862043810501559285920805278919626378904929601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22278862043810501559285920805278919626378904929601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22278862043810501559285920805278919626378904929601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (489879987473593828146658769322262567650625 : Int) * 22278862043810501559285920805278919626378904929601 = (489879987473593828146658769322262567650625 : Int) * 22278862043810501559285920805278919626378904929601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F04LogP1 * (q11EdgeS005G010082F04LogY ^ 2)) = q11EdgeS005G010082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 1 q11EdgeS005G010082F04LogP1 q11EdgeS005G010082F04LogP2 q11EdgeS005G010082F04LogP1_exact hBridge19
theorem q11EdgeS005G010082F04LogP3_exact : (q11EdgeS005G010082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F04LogP3 := by
  have hBridge1 : q11EdgeS005G010082F04LogP3 = N3.frac (342873994563484852186935357691084153549076961157064670624390625) (105157319287139453653632832315479433857385517118730449593180516986880826849) := by simp only [q11EdgeS005G010082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F04LogP2 = N3.frac (489879987473593828146658769322262567650625) (22278862043810501559285920805278919626378904929601) := by simp only [q11EdgeS005G010082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge10 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge9.trans hBridge8
  have hInt11 : (22278862043810501559285920805278919626378904929601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (105157319287139453653632832315479433857385517118730449593180516986880826849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (489879987473593828146658769322262567650625 : Int) * (699914271517300773025 : Int) * (105157319287139453653632832315479433857385517118730449593180516986880826849 : Int) = (342873994563484852186935357691084153549076961157064670624390625 : Int) * 22278862043810501559285920805278919626378904929601 * 4720048945065135821836449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F04LogP2 * (q11EdgeS005G010082F04LogY ^ 2)) = N3.frac (342873994563484852186935357691084153549076961157064670624390625) (105157319287139453653632832315479433857385517118730449593180516986880826849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105157319287139453653632832315479433857385517118730449593180516986880826849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (105157319287139453653632832315479433857385517118730449593180516986880826849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (342873994563484852186935357691084153549076961157064670624390625 : Int) * 105157319287139453653632832315479433857385517118730449593180516986880826849 = (342873994563484852186935357691084153549076961157064670624390625 : Int) * 105157319287139453653632832315479433857385517118730449593180516986880826849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F04LogP2 * (q11EdgeS005G010082F04LogY ^ 2)) = q11EdgeS005G010082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 2 q11EdgeS005G010082F04LogP2 q11EdgeS005G010082F04LogP3 q11EdgeS005G010082F04LogP2_exact hBridge19
theorem q11EdgeS005G010082F04LogP4_exact : (q11EdgeS005G010082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F04LogP4 := by
  have hBridge1 : q11EdgeS005G010082F04LogP4 = N3.frac (239982402127128445975821978076658930870256975772407544721692931670023654732062890625) (496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201) := by simp only [q11EdgeS005G010082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F04LogP3 = N3.frac (342873994563484852186935357691084153549076961157064670624390625) (105157319287139453653632832315479433857385517118730449593180516986880826849) := by simp only [q11EdgeS005G010082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge10 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge9.trans hBridge8
  have hInt11 : (105157319287139453653632832315479433857385517118730449593180516986880826849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (342873994563484852186935357691084153549076961157064670624390625 : Int) * (699914271517300773025 : Int) * (496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201 : Int) = (239982402127128445975821978076658930870256975772407544721692931670023654732062890625 : Int) * 105157319287139453653632832315479433857385517118730449593180516986880826849 * 4720048945065135821836449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F04LogP3 * (q11EdgeS005G010082F04LogY ^ 2)) = N3.frac (239982402127128445975821978076658930870256975772407544721692931670023654732062890625) (496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (239982402127128445975821978076658930870256975772407544721692931670023654732062890625 : Int) * 496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201 = (239982402127128445975821978076658930870256975772407544721692931670023654732062890625 : Int) * 496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F04LogP3 * (q11EdgeS005G010082F04LogY ^ 2)) = q11EdgeS005G010082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 3 q11EdgeS005G010082F04LogP3 q11EdgeS005G010082F04LogP4 q11EdgeS005G010082F04LogP3_exact hBridge19
theorem q11EdgeS005G010082F04LogP5_exact : (q11EdgeS005G010082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F04LogP5 := by
  have hBridge1 : q11EdgeS005G010082F04LogP5 = N3.frac (167967108161781037721290272838062377434535574428863258126248725505551430894129239230881441948228525390625) (2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249) := by simp only [q11EdgeS005G010082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F04LogP4 = N3.frac (239982402127128445975821978076658930870256975772407544721692931670023654732062890625) (496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201) := by simp only [q11EdgeS005G010082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge10 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge9.trans hBridge8
  have hInt11 : (496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (239982402127128445975821978076658930870256975772407544721692931670023654732062890625 : Int) * (699914271517300773025 : Int) * (2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249 : Int) = (167967108161781037721290272838062377434535574428863258126248725505551430894129239230881441948228525390625 : Int) * 496347693967140238699591743203669941982301403424909557883281699118877320416261303444127938766019201 * 4720048945065135821836449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F04LogP4 * (q11EdgeS005G010082F04LogY ^ 2)) = N3.frac (167967108161781037721290272838062377434535574428863258126248725505551430894129239230881441948228525390625) (2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (167967108161781037721290272838062377434535574428863258126248725505551430894129239230881441948228525390625 : Int) * 2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249 = (167967108161781037721290272838062377434535574428863258126248725505551430894129239230881441948228525390625 : Int) * 2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F04LogP4 * (q11EdgeS005G010082F04LogY ^ 2)) = q11EdgeS005G010082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 4 q11EdgeS005G010082F04LogP4 q11EdgeS005G010082F04LogP5 q11EdgeS005G010082F04LogP4_exact hBridge19
theorem q11EdgeS005G010082F04LogP6_exact : (q11EdgeS005G010082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F04LogP6 := by
  have hBridge1 : q11EdgeS005G010082F04LogP6 = N3.frac (117562576147920639973183500066853672594162645289998637654031588977625714954714133786494907517013314462129565323301152587890625) (11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801) := by simp only [q11EdgeS005G010082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F04LogP5 = N3.frac (167967108161781037721290272838062377434535574428863258126248725505551430894129239230881441948228525390625) (2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249) := by simp only [q11EdgeS005G010082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge10 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge9.trans hBridge8
  have hInt11 : (2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (167967108161781037721290272838062377434535574428863258126248725505551430894129239230881441948228525390625 : Int) * (699914271517300773025 : Int) * (11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801 : Int) = (117562576147920639973183500066853672594162645289998637654031588977625714954714133786494907517013314462129565323301152587890625 : Int) * 2342785409295113163304232138180147595860199973802769834090087939560701076243497270975660001352798283454892702811797015657249 * 4720048945065135821836449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F04LogP5 * (q11EdgeS005G010082F04LogY ^ 2)) = N3.frac (117562576147920639973183500066853672594162645289998637654031588977625714954714133786494907517013314462129565323301152587890625) (11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117562576147920639973183500066853672594162645289998637654031588977625714954714133786494907517013314462129565323301152587890625 : Int) * 11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801 = (117562576147920639973183500066853672594162645289998637654031588977625714954714133786494907517013314462129565323301152587890625 : Int) * 11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F04LogP5 * (q11EdgeS005G010082F04LogY ^ 2)) = q11EdgeS005G010082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04LogY ^ 2) 5 q11EdgeS005G010082F04LogP5 q11EdgeS005G010082F04LogP6 q11EdgeS005G010082F04LogP5_exact hBridge19
def q11EdgeS005G010082F04LogPositive : QI := ⟨((1891918773641 : Rat) / 549755813888), ((945959386821 : Rat) / 274877906944)⟩
theorem q11EdgeS005G010082F04LogPositive_exact : logPos q11EdgeS005G010082F04LogArgument q11EdgeS005G010082F04LogK = q11EdgeS005G010082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082F04LogArgument q11EdgeS005G010082F04LogK q11EdgeS005G010082F04LogDown q11EdgeS005G010082F04LogUp q11EdgeS005G010082F04LogY q11EdgeS005G010082F04LogH0 q11EdgeS005G010082F04LogP6 q11EdgeS005G010082F04LogPositive
    q11EdgeS005G010082F04LogDown_exact q11EdgeS005G010082F04LogUp_exact q11EdgeS005G010082F04LogY_exact q11EdgeS005G010082F04LogH0_exact q11EdgeS005G010082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F04LogDown = N3.frac (1073055734831) (1099511627776) := by simp only [q11EdgeS005G010082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F04LogUp = N3.frac (67065983427) (68719476736) := by simp only [q11EdgeS005G010082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F04LogY = N3.frac (-26455892945) (2172567362607) := by simp only [q11EdgeS005G010082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082F04LogH0 = N3.frac (180403393930553016642212819710951590793305073499576102080740695098413395880697676259484453173058313279358883159563919197765148) (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173) := by simp only [q11EdgeS005G010082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F04LogP6 = N3.frac (117562576147920639973183500066853672594162645289998637654031588977625714954714133786494907517013314462129565323301152587890625) (11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801) := by simp only [q11EdgeS005G010082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1073055734831 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2172567362607 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-26455892945 : Int) * 1 < (0 : Int) * 2172567362607 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082F04LogY) = N3.frac (26455892945) (2172567362607) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26455892945) (2172567362607))
  have hInt18 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-26455892945 : Int) * (180403393930553016642212819710951590793305073499576102080740695098413395880697676259484453173058313279358883159563919197765148 : Int) * (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 : Int) = (-4772732876741373372933185726179521130105126647230141859528467575828511040773641715031188734038296294360990491104186399180705038740080860 : Int) * 2172567362607 * 180394476515723713574425874639871364881235397982813277224936771346173982870749289865125820104165467826026738116508370205608173 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0) = N3.frac (-4772732876741373372933185726179521130105126647230141859528467575828511040773641715031188734038296294360990491104186399180705038740080860) (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4772732876741373372933185726179521130105126647230141859528467575828511040773641715031188734038296294360990491104186399180705038740080860 : Int) * (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 : Int) = (-9545465753482746745866371452359042260210253294460283719056935151657022081547283430062377468076592588721980982208372798361410077480161720 : Int) * 1 * 391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) = N3.frac (-9545465753482746745866371452359042260210253294460283719056935151657022081547283430062377468076592588721980982208372798361410077480161720) (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24024384159626874704813317682299602429979408318853527733447810600475941148378018077064617863254994830904033145284487805560412206061039749791050872214670469124207 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26455892945 : Int) * (117562576147920639973183500066853672594162645289998637654031588977625714954714133786494907517013314462129565323301152587890625 : Int) * (24024384159626874704813317682299602429979408318853527733447810600475941148378018077064617863254994830904033145284487805560412206061039749791050872214670469124207 : Int) = (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625 : Int) * 2172567362607 * 11058061799657391333130632357851516223211834281142967996402234927185555569243788467873355755243030244634372716306792961369263577526714570165919268801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) = N3.frac (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625) (24024384159626874704813317682299602429979408318853527733447810600475941148378018077064617863254994830904033145284487805560412206061039749791050872214670469124207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2172567362607 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-26455892945 : Int) * (-26455892945 : Int) * (4720048945065135821836449 : Int) = (699914271517300773025 : Int) * 2172567362607 * 2172567362607 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) = N3.frac (699914271517300773025) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082F04LogY ^ 2) = (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogY) := pow_two q11EdgeS005G010082F04LogY
  have hBridge39 : (q11EdgeS005G010082F04LogY ^ 2) = N3.frac (699914271517300773025) (4720048945065135821836449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4720048945065135821836449 - (699914271517300773025 : Int) * 1) * (4720048945065135821836449 : Int) = (4719349030793618521063424 : Int) * 1 * 4720048945065135821836449 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2)) = N3.frac (4719349030793618521063424) (4720048945065135821836449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24024384159626874704813317682299602429979408318853527733447810600475941148378018077064617863254994830904033145284487805560412206061039749791050872214670469124207 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4720048945065135821836449 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24020821694590295517380690095427249736832340979590228552540241093042634306340210300408252732804116128498206937110403826887963016774880458990734773807310157381632 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4719349030793618521063424 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625 : Int) * 4720048945065135821836449 * (24020821694590295517380690095427249736832340979590228552540241093042634306340210300408252732804116128498206937110403826887963016774880458990734773807310157381632 : Int) = (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625 : Int) * 24024384159626874704813317682299602429979408318853527733447810600475941148378018077064617863254994830904033145284487805560412206061039749791050872214670469124207 * (4719349030793618521063424 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))) = N3.frac (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625) (24020821694590295517380690095427249736832340979590228552540241093042634306340210300408252732804116128498206937110403826887963016774880458990734773807310157381632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24020821694590295517380690095427249736832340979590228552540241093042634306340210300408252732804116128498206937110403826887963016774880458990734773807310157381632 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625 : Int) * (12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816 : Int) = (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625 : Int) * 1 * 24020821694590295517380690095427249736832340979590228552540241093042634306340210300408252732804116128498206937110403826887963016774880458990734773807310157381632 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2)))) = N3.frac (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625) (12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G010082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G010082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G010082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((67065983427 : Int) * 1099511627776 - (1073055734831 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082F04LogUp - q11EdgeS005G010082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1073055734831 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1073055734831 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1073055734831 : Int) = (1 : Int) * 1099511627776 * (1073055734831 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F04LogUp - q11EdgeS005G010082F04LogDown) / q11EdgeS005G010082F04LogDown) = N3.frac (1) (1073055734831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (924801635241726377419156568673949114868045127714223799272799282082141420794098096565717730212958470947180967078750547335186576145832897671143288791581441059192832 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-9545465753482746745866371452359042260210253294460283719056935151657022081547283430062377468076592588721980982208372798361410077480161720 : Int) * 12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816 - (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625 : Int) * 391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011) * (924801635241726377419156568673949114868045127714223799272799282082141420794098096565717730212958470947180967078750547335186576145832897671143288791581441059192832 : Int) = (-22524192276086239195490567644531155704377982607029054203221426299073761425201235046476526993357008840962391232380484978792415975670853964776081758404693372292765 : Int) * 391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 * 12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) = N3.frac (-22524192276086239195490567644531155704377982607029054203221426299073761425201235046476526993357008840962391232380484978792415975670853964776081758404693372292765) (924801635241726377419156568673949114868045127714223799272799282082141420794098096565717730212958470947180967078750547335186576145832897671143288791581441059192832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (924801635241726377419156568673949114868045127714223799272799282082141420794098096565717730212958470947180967078750547335186576145832897671143288791581441059192832 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (88195956730053556196132332675356780516438019534513835837631157119955198363694963127681515713973853201597305972933821424025209059317865149607018355520385843200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-22524192276086239195490567644531155704377982607029054203221426299073761425201235046476526993357008840962391232380484978792415975670853964776081758404693372292765 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 924801635241726377419156568673949114868045127714223799272799282082141420794098096565717730212958470947180967078750547335186576145832897671143288791581441059192832) * (88195956730053556196132332675356780516438019534513835837631157119955198363694963127681515713973853201597305972933821424025209059317865149607018355520385843200000000000000000000 : Int) = (303515819353967831990900987634247819920877648534082920874616105583781717060471702168036880733195839569442700553571288341468273481161271653380181718719183202077021415547484648947 : Int) * 924801635241726377419156568673949114868045127714223799272799282082141420794098096565717730212958470947180967078750547335186576145832897671143288791581441059192832 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) + ((q11EdgeS005G010082F04LogK : Rat) * L2.lo)) = N3.frac (303515819353967831990900987634247819920877648534082920874616105583781717060471702168036880733195839569442700553571288341468273481161271653380181718719183202077021415547484648947) (88195956730053556196132332675356780516438019534513835837631157119955198363694963127681515713973853201597305972933821424025209059317865149607018355520385843200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-9545465753482746745866371452359042260210253294460283719056935151657022081547283430062377468076592588721980982208372798361410077480161720 : Int) * 12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816 + (3110222928907798935486430348609081105131247375710212436970905665640307915121002646533916760057780013549720036912639606860344078369140625 : Int) * 391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011) * (308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944 : Int) = (-7508064092028746398496696223400034634447305898918456134910412028992634017495313842334672795312693402184941669733145360223443106261723139425541755138874841545505 : Int) * 391919152072636267166278307270564537125766950379450649614723221215891018965664579248194557729924708449515224341645668545238126735053787011 * 12010410847295147758690345047713624868416170489795114276270120546521317153170105150204126366402058064249103468555201913443981508387440229495367386903655078690816 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) = N3.frac (-7508064092028746398496696223400034634447305898918456134910412028992634017495313842334672795312693402184941669733145360223443106261723139425541755138874841545505) (308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1073055734831 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7508064092028746398496696223400034634447305898918456134910412028992634017495313842334672795312693402184941669733145360223443106261723139425541755138874841545505 : Int) * 1073055734831 + (1 : Int) * 308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944) * (308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944 : Int) = (-7508064091741466621928713565866989911458708359008048132214323225913604046685453527547234695724154369865759056684312889934125341615860116345544439381956297800481 : Int) * 308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944 * 1073055734831 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) + ((q11EdgeS005G010082F04LogUp - q11EdgeS005G010082F04LogDown) / q11EdgeS005G010082F04LogDown)) = N3.frac (-7508064091741466621928713565866989911458708359008048132214323225913604046685453527547234695724154369865759056684312889934125341615860116345544439381956297800481) (308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (29398652243351185398710777558452260172146006511504611945877052373318399454564987709227171904657951067199101990977940474675069686439288383202339451840128614400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7508064091741466621928713565866989911458708359008048132214323225913604046685453527547234695724154369865759056684312889934125341615860116345544439381956297800481 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944) * (29398652243351185398710777558452260172146006511504611945877052373318399454564987709227171904657951067199101990977940474675069686439288383202339451840128614400000000000000000000 : Int) = (101171939784683341131567585475248630462348926934118906140999261778071691060559610576622007132437090649219296597481028591892252226640022347913206595734432583499215015482873911471 : Int) * 308267211747242125806385522891316371622681709238074599757599760694047140264699365521905910070986156982393655692916849111728858715277632557047762930527147019730944 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) + ((q11EdgeS005G010082F04LogUp - q11EdgeS005G010082F04LogDown) / q11EdgeS005G010082F04LogDown)) + ((q11EdgeS005G010082F04LogK : Rat) * L2.hi)) = N3.frac (101171939784683341131567585475248630462348926934118906140999261778071691060559610576622007132437090649219296597481028591892252226640022347913206595734432583499215015482873911471) (29398652243351185398710777558452260172146006511504611945877052373318399454564987709227171904657951067199101990977940474675069686439288383202339451840128614400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (88195956730053556196132332675356780516438019534513835837631157119955198363694963127681515713973853201597305972933821424025209059317865149607018355520385843200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3783837547282 : Int) * 88195956730053556196132332675356780516438019534513835837631157119955198363694963127681515713973853201597305972933821424025209059317865149607018355520385843200000000000000000000 ≤ (303515819353967831990900987634247819920877648534082920874616105583781717060471702168036880733195839569442700553571288341468273481161271653380181718719183202077021415547484648947 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (303515819353967831990900987634247819920877648534082920874616105583781717060471702168036880733195839569442700553571288341468273481161271653380181718719183202077021415547484648947 : Int) * 1099511627776 < ((3783837547282 : Int)+1) * 88195956730053556196132332675356780516438019534513835837631157119955198363694963127681515713973853201597305972933821424025209059317865149607018355520385843200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) + ((q11EdgeS005G010082F04LogK : Rat) * L2.lo))) = N3.frac (3783837547282) 1099511627776 := root129_rdn_cert (3783837547282 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29398652243351185398710777558452260172146006511504611945877052373318399454564987709227171904657951067199101990977940474675069686439288383202339451840128614400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3783837547284 : Int)-1) * 29398652243351185398710777558452260172146006511504611945877052373318399454564987709227171904657951067199101990977940474675069686439288383202339451840128614400000000000000000000 < (101171939784683341131567585475248630462348926934118906140999261778071691060559610576622007132437090649219296597481028591892252226640022347913206595734432583499215015482873911471 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (101171939784683341131567585475248630462348926934118906140999261778071691060559610576622007132437090649219296597481028591892252226640022347913206595734432583499215015482873911471 : Int) * 1099511627776 ≤ (3783837547284 : Int) * 29398652243351185398710777558452260172146006511504611945877052373318399454564987709227171904657951067199101990977940474675069686439288383202339451840128614400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) + ((q11EdgeS005G010082F04LogUp - q11EdgeS005G010082F04LogDown) / q11EdgeS005G010082F04LogDown)) + ((q11EdgeS005G010082F04LogK : Rat) * L2.hi))) = N3.frac (3783837547284) 1099511627776 := root129_rup_cert (3783837547284 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082F04LogPositive.lo = N3.frac (1891918773641) (549755813888) := by simp only [q11EdgeS005G010082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082F04LogPositive.hi = N3.frac (945959386821) (274877906944) := by simp only [q11EdgeS005G010082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3783837547282 : Int) * 549755813888 = (1891918773641 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) + ((q11EdgeS005G010082F04LogK : Rat) * L2.lo))) = q11EdgeS005G010082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3783837547284 : Int) * 274877906944 = (945959386821 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082F04LogY * q11EdgeS005G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F04LogY) * q11EdgeS005G010082F04LogP6) / ((1 : Rat) - (q11EdgeS005G010082F04LogY ^ 2))))) + ((q11EdgeS005G010082F04LogUp - q11EdgeS005G010082F04LogDown) / q11EdgeS005G010082F04LogDown)) + ((q11EdgeS005G010082F04LogK : Rat) * L2.hi))) = q11EdgeS005G010082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082F04LogValue : QI := ⟨((1891918773641 : Rat) / 549755813888), ((945959386821 : Rat) / 274877906944)⟩
theorem q11EdgeS005G010082F04LogValue_exact : logI q11EdgeS005G010082F04LogArgument = q11EdgeS005G010082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082F04LogArgument q11EdgeS005G010082F04LogK q11EdgeS005G010082F04LogPositive q11EdgeS005G010082F04LogValue q11EdgeS005G010082F04LogK_exact q11EdgeS005G010082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F04LogArgument = N3.frac (4054989815586050487066928506107060063932975961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (4054989815586050487066928506107060063932975961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F04LogPositive.lo = N3.frac (1891918773641) (549755813888) := by simp only [q11EdgeS005G010082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082F04LogPositive.hi = N3.frac (945959386821) (274877906944) := by simp only [q11EdgeS005G010082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082F04LogValue.lo = N3.frac (1891918773641) (549755813888) := by simp only [q11EdgeS005G010082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082F04LogValue.hi = N3.frac (945959386821) (274877906944) := by simp only [q11EdgeS005G010082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1891918773641 : Int) * 549755813888 = (1891918773641 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F04LogPositive.lo = q11EdgeS005G010082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (945959386821 : Int) * 274877906944 = (945959386821 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082F04LogPositive.hi = q11EdgeS005G010082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082F04AtanMagnitude : Rat := ((62348324861192230143781 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082F04AtanReduced : Rat := ((12948984616150000000000 : Rat) / 62348324861192230143781)
def q11EdgeS005G010082F04AtanRatio : Rat := ((-10552386396592230143781 : Rat) / 262342284060918920575124)
def q11EdgeS005G010082F04AtanDown : Rat := ((-2764153991 : Rat) / 68719476736)
def q11EdgeS005G010082F04AtanUp : Rat := ((-44226463855 : Rat) / 1099511627776)
def q11EdgeS005G010082F04AtanIndex : Nat := 1
theorem q11EdgeS005G010082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082F04AtanArgument = q11EdgeS005G010082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082F04AtanArgument = N3.frac (62348324861192230143781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12948984616150000000000 ≤ (62348324861192230143781 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082F04AtanMagnitude = N3.frac (62348324861192230143781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (62348324861192230143781 : Int) * 12948984616150000000000 = (62348324861192230143781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082F04AtanArgument = q11EdgeS005G010082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082F04AtanMagnitude = q11EdgeS005G010082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G010082F04AtanMagnitude = N3.frac (62348324861192230143781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12948984616150000000000 < (62348324861192230143781 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12948984616150000000000 * (62348324861192230143781 : Int) = (12948984616150000000000 : Int) * 1 * (62348324861192230143781 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G010082F04AtanMagnitude) = N3.frac (12948984616150000000000) (62348324861192230143781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G010082F04AtanReduced = N3.frac (12948984616150000000000) (62348324861192230143781) := by simp only [q11EdgeS005G010082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12948984616150000000000 : Int) * 62348324861192230143781 = (12948984616150000000000 : Int) * 62348324861192230143781 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G010082F04AtanMagnitude) = q11EdgeS005G010082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G010082F04AtanIndex_exact : atIdx q11EdgeS005G010082F04AtanReduced = q11EdgeS005G010082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G010082F04AtanReduced = N3.frac (12948984616150000000000) (62348324861192230143781) := by simp only [q11EdgeS005G010082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (62348324861192230143781 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 62348324861192230143781 ≤ (12948984616150000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (62348324861192230143781 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (12948984616150000000000 : Int) * 8 < (3 : Int) * 62348324861192230143781 := by decide +kernel
  have hBridge25 : q11EdgeS005G010082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G010082F04AtanIndex]
theorem q11EdgeS005G010082F04AtanRatio_exact : (q11EdgeS005G010082F04AtanReduced - (q11EdgeS005G010082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082F04AtanReduced * ((q11EdgeS005G010082F04AtanIndex : Rat) / 4)) = q11EdgeS005G010082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G010082F04AtanReduced = N3.frac (12948984616150000000000) (62348324861192230143781) := by simp only [q11EdgeS005G010082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G010082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G010082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (249393299444768920575124 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12948984616150000000000 : Int) * 4 - (1 : Int) * 62348324861192230143781) * (249393299444768920575124 : Int) = (-10552386396592230143781 : Int) * 62348324861192230143781 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082F04AtanReduced - ((q11EdgeS005G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10552386396592230143781) (249393299444768920575124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12948984616150000000000 : Int) * (1 : Int) * (62348324861192230143781 : Int) = (3237246154037500000000 : Int) * 62348324861192230143781 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F04AtanReduced * ((q11EdgeS005G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3237246154037500000000) (62348324861192230143781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 62348324861192230143781 + (3237246154037500000000 : Int) * 1) * (62348324861192230143781 : Int) = (65585571015229730143781 : Int) * 1 * 62348324861192230143781 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082F04AtanReduced * ((q11EdgeS005G010082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (65585571015229730143781) (62348324861192230143781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (249393299444768920575124 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (62348324861192230143781 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (262342284060918920575124 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65585571015229730143781 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-10552386396592230143781 : Int) * 62348324861192230143781 * (262342284060918920575124 : Int) = (-10552386396592230143781 : Int) * 249393299444768920575124 * (65585571015229730143781 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082F04AtanReduced - ((q11EdgeS005G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F04AtanReduced * ((q11EdgeS005G010082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10552386396592230143781) (262342284060918920575124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082F04AtanRatio = N3.frac (-10552386396592230143781) (262342284060918920575124) := by simp only [q11EdgeS005G010082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (262342284060918920575124 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (262342284060918920575124 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-10552386396592230143781 : Int) * 262342284060918920575124 = (-10552386396592230143781 : Int) * 262342284060918920575124 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082F04AtanReduced - ((q11EdgeS005G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F04AtanReduced * ((q11EdgeS005G010082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082F04AtanDown_exact : rdn q11EdgeS005G010082F04AtanRatio = q11EdgeS005G010082F04AtanDown := by
  have hBridge1 : q11EdgeS005G010082F04AtanRatio = N3.frac (-10552386396592230143781) (262342284060918920575124) := by simp only [q11EdgeS005G010082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (262342284060918920575124 : Nat) := by decide +kernel
  have hInt3 : (-44226463856 : Int) * 262342284060918920575124 ≤ (-10552386396592230143781 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-10552386396592230143781 : Int) * 1099511627776 < ((-44226463856 : Int)+1) * 262342284060918920575124 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082F04AtanRatio) = N3.frac (-44226463856) 1099511627776 := root129_rdn_cert (-44226463856 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-44226463856 : Int) * 68719476736 = (-2764153991 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082F04AtanRatio) = q11EdgeS005G010082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082F04AtanUp_exact : rup q11EdgeS005G010082F04AtanRatio = q11EdgeS005G010082F04AtanUp := by
  have hBridge1 : q11EdgeS005G010082F04AtanRatio = N3.frac (-10552386396592230143781) (262342284060918920575124) := by simp only [q11EdgeS005G010082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (262342284060918920575124 : Nat) := by decide +kernel
  have hInt3 : ((-44226463855 : Int)-1) * 262342284060918920575124 < (-10552386396592230143781 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-10552386396592230143781 : Int) * 1099511627776 ≤ (-44226463855 : Int) * 262342284060918920575124 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082F04AtanRatio) = N3.frac (-44226463855) 1099511627776 := root129_rup_cert (-44226463855 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F04AtanUp = N3.frac (-44226463855) (1099511627776) := by simp only [q11EdgeS005G010082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-44226463855 : Int) * 1099511627776 = (-44226463855 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082F04AtanRatio) = q11EdgeS005G010082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082F04AtanH0 : Rat := ((8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS005G010082F04AtanH1 : Rat := ((573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS005G010082F04AtanH2 : Rat := ((72897181123819871414455245746240346852479731644535855284593455879573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS005G010082F04AtanH3 : Rat := ((2204999179706311615382381034634292260620644575 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G010082F04AtanH4 : Rat := ((51877266385992446297927 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G010082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F04AtanP1 : Rat := ((7640547285961228081 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G010082F04AtanP2 : Rat := ((58377962829009488435024579593702942561 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G010082F04AtanP3 : Rat := ((446039585453133903284284072222123790711646336046963255441 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G010082F04AtanP4 : Rat := ((3407986544065213514255340668475483822256715087854024165803597643590065238721 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G010082F04AtanP5 : Rat := ((26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G010082F04AtanP6 : Rat := ((198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G010082F04AtanH6_exact : hsum (-q11EdgeS005G010082F04AtanDown ^ 2) 6 0 = q11EdgeS005G010082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge8 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (-7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082F04AtanH5_exact : hsum (-q11EdgeS005G010082F04AtanDown ^ 2) 5 1 = q11EdgeS005G010082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge8 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (-7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7640547285961228081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH6)) = q11EdgeS005G010082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F04AtanDown ^ 2) 5 0 q11EdgeS005G010082F04AtanH6 q11EdgeS005G010082F04AtanH5 q11EdgeS005G010082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d6042fd5b38041a : q11EdgeS005G010082F04AtanH4 = N3.frac (51877266385992446297927) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanH4_exact : hsum (-q11EdgeS005G010082F04AtanDown ^ 2) 4 2 = q11EdgeS005G010082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge8 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (-7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F04AtanH4 = N3.frac (51877266385992446297927) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8d6042fd5b38041a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7640547285961228081 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-7640547285961228081 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH5) = N3.frac (-7640547285961228081) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-7640547285961228081 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51877266385992446297927 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH5)) = N3.frac (51877266385992446297927) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51877266385992446297927 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51877266385992446297927 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH5)) = q11EdgeS005G010082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F04AtanDown ^ 2) 4 1 q11EdgeS005G010082F04AtanH5 q11EdgeS005G010082F04AtanH4 q11EdgeS005G010082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fc8e612f12f5114f : q11EdgeS005G010082F04AtanH3 = N3.frac (2204999179706311615382381034634292260620644575) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanH3_exact : hsum (-q11EdgeS005G010082F04AtanDown ^ 2) 3 3 = q11EdgeS005G010082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge8 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (-7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F04AtanH3 = N3.frac (2204999179706311615382381034634292260620644575) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fc8e612f12f5114f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F04AtanH4 = N3.frac (51877266385992446297927) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8d6042fd5b38041a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7640547285961228081 : Int) * (51877266385992446297927 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-396370706888582232807867765413646924488087 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH4) = N3.frac (-396370706888582232807867765413646924488087) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-396370706888582232807867765413646924488087 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2204999179706311615382381034634292260620644575 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH4)) = N3.frac (2204999179706311615382381034634292260620644575) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2204999179706311615382381034634292260620644575 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2204999179706311615382381034634292260620644575 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH4)) = q11EdgeS005G010082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F04AtanDown ^ 2) 3 2 q11EdgeS005G010082F04AtanH4 q11EdgeS005G010082F04AtanH3 q11EdgeS005G010082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d56853be6496647 : q11EdgeS005G010082F04AtanH2 = N3.frac (72897181123819871414455245746240346852479731644535855284593455879573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanH2_exact : hsum (-q11EdgeS005G010082F04AtanDown ^ 2) 2 4 = q11EdgeS005G010082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge8 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (-7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F04AtanH2 = N3.frac (72897181123819871414455245746240346852479731644535855284593455879573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_5d56853be6496647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F04AtanH3 = N3.frac (2204999179706311615382381034634292260620644575) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fc8e612f12f5114f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7640547285961228081 : Int) * (2204999179706311615382381034634292260620644575 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-16847400498051793440389487708652548902913893608935762928810310575 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH3) = N3.frac (-16847400498051793440389487708652548902913893608935762928810310575) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-16847400498051793440389487708652548902913893608935762928810310575 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72897181123819871414455245746240346852479731644535855284593455879573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH3)) = N3.frac (72897181123819871414455245746240346852479731644535855284593455879573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72897181123819871414455245746240346852479731644535855284593455879573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72897181123819871414455245746240346852479731644535855284593455879573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH3)) = q11EdgeS005G010082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F04AtanDown ^ 2) 2 3 q11EdgeS005G010082F04AtanH3 q11EdgeS005G010082F04AtanH2 q11EdgeS005G010082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5499f2c4366ce10b : q11EdgeS005G010082F04AtanH1 = N3.frac (573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanH1_exact : hsum (-q11EdgeS005G010082F04AtanDown ^ 2) 1 5 = q11EdgeS005G010082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge8 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (-7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F04AtanH1 = N3.frac (573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_5499f2c4366ce10b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F04AtanH2 = N3.frac (72897181123819871414455245746240346852479731644535855284593455879573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_5d56853be6496647
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7640547285961228081 : Int) * (72897181123819871414455245746240346852479731644535855284593455879573 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-556974359389825984886723936029828052630214330703970496719925605960342248569585121889413 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH2) = N3.frac (-556974359389825984886723936029828052630214330703970496719925605960342248569585121889413) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-556974359389825984886723936029828052630214330703970496719925605960342248569585121889413 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH2)) = N3.frac (573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH2)) = q11EdgeS005G010082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F04AtanDown ^ 2) 1 4 q11EdgeS005G010082F04AtanH2 q11EdgeS005G010082F04AtanH1 q11EdgeS005G010082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_808a629b72e21086 : q11EdgeS005G010082F04AtanH0 = N3.frac (8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanH0_exact : hsum (-q11EdgeS005G010082F04AtanDown ^ 2) 0 6 = q11EdgeS005G010082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge8 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (-7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F04AtanH0 = N3.frac (8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_808a629b72e21086
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F04AtanH1 = N3.frac (573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_5499f2c4366ce10b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7640547285961228081 : Int) * (573851363693913745704579772673548242263396639840232643147015967705638876800906463618790267 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-4384538479416682285870041175329931421540528467781180204020781678070730758845664596567829988596061178889887627 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH1) = N3.frac (-4384538479416682285870041175329931421540528467781180204020781678070730758845664596567829988596061178889887627) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-4384538479416682285870041175329931421540528467781180204020781678070730758845664596567829988596061178889887627 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH1)) = N3.frac (8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F04AtanDown ^ 2)) * q11EdgeS005G010082F04AtanH1)) = q11EdgeS005G010082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F04AtanDown ^ 2) 0 5 q11EdgeS005G010082F04AtanH1 q11EdgeS005G010082F04AtanH0 q11EdgeS005G010082F04AtanH1_exact hBridge33
theorem q11EdgeS005G010082F04AtanP0_exact : (q11EdgeS005G010082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G010082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac62d86c6c73a910 : q11EdgeS005G010082F04AtanP1 = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanP1_exact : (q11EdgeS005G010082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G010082F04AtanP1 = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ac62d86c6c73a910
  have hBridge2 : q11EdgeS005G010082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge10 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7640547285961228081 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F04AtanP0 * (q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7640547285961228081 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (7640547285961228081 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F04AtanP0 * (q11EdgeS005G010082F04AtanDown ^ 2)) = q11EdgeS005G010082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04AtanDown ^ 2) 0 q11EdgeS005G010082F04AtanP0 q11EdgeS005G010082F04AtanP1 q11EdgeS005G010082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e68050d65b1fe844 : q11EdgeS005G010082F04AtanP2 = N3.frac (58377962829009488435024579593702942561) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanP2_exact : (q11EdgeS005G010082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G010082F04AtanP2 = N3.frac (58377962829009488435024579593702942561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e68050d65b1fe844
  have hBridge2 : q11EdgeS005G010082F04AtanP1 = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ac62d86c6c73a910
  have hBridge3 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge10 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7640547285961228081 : Int) * (7640547285961228081 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (58377962829009488435024579593702942561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F04AtanP1 * (q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (58377962829009488435024579593702942561) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58377962829009488435024579593702942561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (58377962829009488435024579593702942561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F04AtanP1 * (q11EdgeS005G010082F04AtanDown ^ 2)) = q11EdgeS005G010082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04AtanDown ^ 2) 1 q11EdgeS005G010082F04AtanP1 q11EdgeS005G010082F04AtanP2 q11EdgeS005G010082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_56ce5180837c1f48 : q11EdgeS005G010082F04AtanP3 = N3.frac (446039585453133903284284072222123790711646336046963255441) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanP3_exact : (q11EdgeS005G010082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G010082F04AtanP3 = N3.frac (446039585453133903284284072222123790711646336046963255441) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_56ce5180837c1f48
  have hBridge2 : q11EdgeS005G010082F04AtanP2 = N3.frac (58377962829009488435024579593702942561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e68050d65b1fe844
  have hBridge3 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge10 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58377962829009488435024579593702942561 : Int) * (7640547285961228081 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (446039585453133903284284072222123790711646336046963255441 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F04AtanP2 * (q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (446039585453133903284284072222123790711646336046963255441) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446039585453133903284284072222123790711646336046963255441 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (446039585453133903284284072222123790711646336046963255441 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F04AtanP2 * (q11EdgeS005G010082F04AtanDown ^ 2)) = q11EdgeS005G010082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04AtanDown ^ 2) 2 q11EdgeS005G010082F04AtanP2 q11EdgeS005G010082F04AtanP3 q11EdgeS005G010082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6995530f3858bdf9 : q11EdgeS005G010082F04AtanP4 = N3.frac (3407986544065213514255340668475483822256715087854024165803597643590065238721) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanP4_exact : (q11EdgeS005G010082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G010082F04AtanP4 = N3.frac (3407986544065213514255340668475483822256715087854024165803597643590065238721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6995530f3858bdf9
  have hBridge2 : q11EdgeS005G010082F04AtanP3 = N3.frac (446039585453133903284284072222123790711646336046963255441) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_56ce5180837c1f48
  have hBridge3 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge10 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446039585453133903284284072222123790711646336046963255441 : Int) * (7640547285961228081 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (3407986544065213514255340668475483822256715087854024165803597643590065238721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F04AtanP3 * (q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (3407986544065213514255340668475483822256715087854024165803597643590065238721) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3407986544065213514255340668475483822256715087854024165803597643590065238721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (3407986544065213514255340668475483822256715087854024165803597643590065238721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F04AtanP3 * (q11EdgeS005G010082F04AtanDown ^ 2)) = q11EdgeS005G010082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04AtanDown ^ 2) 3 q11EdgeS005G010082F04AtanP3 q11EdgeS005G010082F04AtanP4 q11EdgeS005G010082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_150aca7f9e943a7e : q11EdgeS005G010082F04AtanP5 = N3.frac (26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanP5_exact : (q11EdgeS005G010082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G010082F04AtanP5 = N3.frac (26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_150aca7f9e943a7e
  have hBridge2 : q11EdgeS005G010082F04AtanP4 = N3.frac (3407986544065213514255340668475483822256715087854024165803597643590065238721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6995530f3858bdf9
  have hBridge3 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge10 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3407986544065213514255340668475483822256715087854024165803597643590065238721 : Int) * (7640547285961228081 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F04AtanP4 * (q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F04AtanP4 * (q11EdgeS005G010082F04AtanDown ^ 2)) = q11EdgeS005G010082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04AtanDown ^ 2) 4 q11EdgeS005G010082F04AtanP4 q11EdgeS005G010082F04AtanP5 q11EdgeS005G010082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_adf297b0cf483b52 : q11EdgeS005G010082F04AtanP6 = N3.frac (198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanP6_exact : (q11EdgeS005G010082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G010082F04AtanP6 = N3.frac (198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_adf297b0cf483b52
  have hBridge2 : q11EdgeS005G010082F04AtanP5 = N3.frac (26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_150aca7f9e943a7e
  have hBridge3 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2764153991 : Int) * (-2764153991 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7640547285961228081 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F04AtanDown ^ 2) = (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanDown) := pow_two q11EdgeS005G010082F04AtanDown
  have hBridge10 : (q11EdgeS005G010082F04AtanDown ^ 2) = N3.frac (7640547285961228081) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26038882339849852345114579066433370261964913547535968149616737875987488598526813782565593724401 : Int) * (7640547285961228081 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F04AtanP5 * (q11EdgeS005G010082F04AtanDown ^ 2)) = N3.frac (198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F04AtanP5 * (q11EdgeS005G010082F04AtanDown ^ 2)) = q11EdgeS005G010082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F04AtanDown ^ 2) 5 q11EdgeS005G010082F04AtanP5 q11EdgeS005G010082F04AtanP6 q11EdgeS005G010082F04AtanP5_exact hBridge19
def q11EdgeS005G010082F04AtanSeries : QI := ⟨((-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999 : Rat) / (45045 * 2 ^ 468)), ((-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS005G010082F04AtanShifted : QI := ⟨((670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369 : Rat) / (4295825958251953125 * 2 ^ 468)), ((670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G010082F04AtanPositive : QI := ⟨((4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G010082F04AtanValue : QI := ⟨((1501954572445 : Rat) / 1099511627776), ((1501954572447 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c9293958060c67d5 : q11EdgeS005G010082F04AtanSeries.lo = N3.frac (-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e43e8742ae70ff05 : q11EdgeS005G010082F04AtanSeries.hi = N3.frac (-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanSeries_exact : atser q11EdgeS005G010082F04AtanRatio = q11EdgeS005G010082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082F04AtanRatio q11EdgeS005G010082F04AtanDown q11EdgeS005G010082F04AtanUp q11EdgeS005G010082F04AtanH0 q11EdgeS005G010082F04AtanP6 q11EdgeS005G010082F04AtanSeries
    q11EdgeS005G010082F04AtanDown_exact q11EdgeS005G010082F04AtanUp_exact q11EdgeS005G010082F04AtanH0_exact q11EdgeS005G010082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F04AtanDown = N3.frac (-2764153991) (68719476736) := by simp only [q11EdgeS005G010082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F04AtanUp = N3.frac (-44226463855) (1099511627776) := by simp only [q11EdgeS005G010082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F04AtanH0 = N3.frac (8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_808a629b72e21086
  have hBridge7 : q11EdgeS005G010082F04AtanP6 = N3.frac (198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_adf297b0cf483b52
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2764153991 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-2764153991 : Int) * (8133315510831915452351180226699722868435199503499547171796742434681033541263272592005149199414627494826764804213 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-22481736529328242827791085157192323725379124632479491781614728241622635675087738116911947852112397453603733787183697564083 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanH0) = N3.frac (-22481736529328242827791085157192323725379124632479491781614728241622635675087738116911947852112397453603733787183697564083) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G010082F04AtanDown) = N3.frac (2764153991) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2764153991) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2764153991 : Int) * (198951311791203541546034743497783158349606278982156661024029541311866090539457971691653436104644975713616616104481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (549932062502340628057806246464058616804649169327187752356805403519094029822210095428248866797517903256891442449116029133671 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G010082F04AtanDown) * q11EdgeS005G010082F04AtanP6) = N3.frac (549932062502340628057806246464058616804649169327187752356805403519094029822210095428248866797517903256891442449116029133671) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549932062502340628057806246464058616804649169327187752356805403519094029822210095428248866797517903256891442449116029133671 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (549932062502340628057806246464058616804649169327187752356805403519094029822210095428248866797517903256891442449116029133671 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G010082F04AtanDown) * q11EdgeS005G010082F04AtanP6) / (13 : Rat)) = N3.frac (549932062502340628057806246464058616804649169327187752356805403519094029822210095428248866797517903256891442449116029133671) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-22481736529328242827791085157192323725379124632479491781614728241622635675087738116911947852112397453603733787183697564083 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (549932062502340628057806246464058616804649169327187752356805403519094029822210095428248866797517903256891442449116029133671 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanH0) - (((-q11EdgeS005G010082F04AtanDown) * q11EdgeS005G010082F04AtanP6) / (13 : Rat))) = N3.frac (-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-22481736529328242827791085157192323725379124632479491781614728241622635675087738116911947852112397453603733787183697564083 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (549932062502340628057806246464058616804649169327187752356805403519094029822210095428248866797517903256891442449116029133671 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-1380170987816475898259375924179848472558423395319885075391675348802279963515731859613704905230964523330459792804165623500294240075508096512479969 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanH0) + (((-q11EdgeS005G010082F04AtanDown) * q11EdgeS005G010082F04AtanP6) / (13 : Rat))) = N3.frac (-1380170987816475898259375924179848472558423395319885075391675348802279963515731859613704905230964523330459792804165623500294240075508096512479969) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-44226463855 : Int) * 68719476736 - (-2764153991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G010082F04AtanUp - q11EdgeS005G010082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1380170987816475898259375924179848472558423395319885075391675348802279963515731859613704905230964523330459792804165623500294240075508096512479969 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanH0) + (((-q11EdgeS005G010082F04AtanDown) * q11EdgeS005G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F04AtanUp - q11EdgeS005G010082F04AtanDown)) = N3.frac (-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G010082F04AtanSeries.lo = N3.frac (-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c9293958060c67d5
  have hBridge53 : q11EdgeS005G010082F04AtanSeries.hi = N3.frac (-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e43e8742ae70ff05
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanH0) - (((-q11EdgeS005G010082F04AtanDown) * q11EdgeS005G010082F04AtanP6) / (13 : Rat))) = q11EdgeS005G010082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G010082F04AtanDown * q11EdgeS005G010082F04AtanH0) + (((-q11EdgeS005G010082F04AtanDown) * q11EdgeS005G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F04AtanUp - q11EdgeS005G010082F04AtanDown)) = q11EdgeS005G010082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a56935fdd6ccecf2 : q11EdgeS005G010082F04AtanShifted.lo = N3.frac (670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3398c7d343abd746 : q11EdgeS005G010082F04AtanShifted.hi = N3.frac (670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanShifted_exact : atanS q11EdgeS005G010082F04AtanReduced = q11EdgeS005G010082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082F04AtanReduced q11EdgeS005G010082F04AtanRatio q11EdgeS005G010082F04AtanIndex q11EdgeS005G010082F04AtanSeries q11EdgeS005G010082F04AtanShifted
    q11EdgeS005G010082F04AtanIndex_exact q11EdgeS005G010082F04AtanRatio_exact q11EdgeS005G010082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F04AtanSeries.lo = N3.frac (-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c9293958060c67d5
  have hBridge9 : q11EdgeS005G010082F04AtanSeries.hi = N3.frac (-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e43e8742ae70ff05
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-1380170987816475902070405117321069024999020683315811289847894092239691087348393306001026531898880484648224439710964693070551936247882178408819999 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G010082F04AtanSeries.lo) = N3.frac (670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-1380170987785252171666457897842421055827242093964561498376599434395141400338535455411178803683505611549719550980316376725855134102249061277684449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G010082F04AtanSeries.hi) = N3.frac (670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082F04AtanShifted.lo = N3.frac (670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a56935fdd6ccecf2
  have hBridge21 : q11EdgeS005G010082F04AtanShifted.hi = N3.frac (670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3398c7d343abd746
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G010082F04AtanSeries.lo) = q11EdgeS005G010082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G010082F04AtanSeries.hi) = q11EdgeS005G010082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b61f0122978d63e1 : q11EdgeS005G010082F04AtanPositive.lo = N3.frac (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47295dd7adb7021c : q11EdgeS005G010082F04AtanPositive.hi = N3.frac (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F04AtanPositive_exact : atanP q11EdgeS005G010082F04AtanMagnitude = q11EdgeS005G010082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082F04AtanMagnitude q11EdgeS005G010082F04AtanReduced q11EdgeS005G010082F04AtanShifted q11EdgeS005G010082F04AtanPositive
    q11EdgeS005G010082F04AtanReduced_exact q11EdgeS005G010082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F04AtanMagnitude = N3.frac (62348324861192230143781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12948984616150000000000 < (62348324861192230143781 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G010082F04AtanShifted.lo = N3.frac (670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a56935fdd6ccecf2
  have hBridge24 : q11EdgeS005G010082F04AtanShifted.hi = N3.frac (670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3398c7d343abd746
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (670447813015935838524311546650923989473307330492126983784677766650104203884745379902965245029580077637232374939506794283165293117683639507684488290332454391023 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F04AtanShifted.hi) = N3.frac (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (670447813012958111542899715712444363344559895288960642879638332207715314296020576571921067627758758508656770505714023083687761407667080386816571885854503236369 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F04AtanShifted.lo) = N3.frac (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G010082F04AtanPositive.lo = N3.frac (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b61f0122978d63e1
  have hBridge46 : q11EdgeS005G010082F04AtanPositive.hi = N3.frac (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_47295dd7adb7021c
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F04AtanShifted.hi) = q11EdgeS005G010082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F04AtanShifted.lo) = q11EdgeS005G010082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G010082F04AtanValue_exact : atanI q11EdgeS005G010082F04AtanArgument = q11EdgeS005G010082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082F04AtanArgument q11EdgeS005G010082F04AtanMagnitude q11EdgeS005G010082F04AtanPositive q11EdgeS005G010082F04AtanValue
    q11EdgeS005G010082F04AtanMagnitude_exact q11EdgeS005G010082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F04AtanArgument = N3.frac (62348324861192230143781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12948984616150000000000 ≤ (62348324861192230143781 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F04AtanPositive.lo = N3.frac (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b61f0122978d63e1
  have hBridge10 : q11EdgeS005G010082F04AtanPositive.hi = N3.frac (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_47295dd7adb7021c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1501954572445 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 761251094824910753477646191714965537747839937544925172487024333612007960337398881943926833197183646757536451384953417893942245432763317347490885855520449626112 rfl
  have hInt13 : (4472410099507620875238299518518525654352327616140553362313983278728041625577168316844102358080398995288213095481140624737784241502691791265125893323772735025937 : Int) * 1099511627776 < ((1501954572445 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2512793938764650485001782900916550887248137571671099030050948268597181712969402063678900754742964334310918327190472580607664367603331400604509114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS005G010082F04AtanPositive.lo) = N3.frac (1501954572445) 1099511627776 := root129_rdn_cert (1501954572445 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1501954572447 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 761251519639239566260403906525200984622617745155579802222482679896458805182031781982024089281620449771013823443484036993860805322349015429149399298154352869375 rfl
  have hInt17 : (4472410099510598602236081574624953086673472196806877285344002600716510636178582983186192483848754319144902837854634135842604047105585480378501842793431159770351 : Int) * 1099511627776 ≤ (1501954572447 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2512793513950321672219025186106315440373359764060444400315489922312730868124769163640803498658527531297440955131941961507745807713745702522850600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS005G010082F04AtanPositive.hi) = N3.frac (1501954572447) 1099511627776 := root129_rup_cert (1501954572447 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082F04AtanValue.lo = N3.frac (1501954572445) (1099511627776) := by simp only [q11EdgeS005G010082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082F04AtanValue.hi = N3.frac (1501954572447) (1099511627776) := by simp only [q11EdgeS005G010082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1501954572445 : Int) * 1099511627776 = (1501954572445 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082F04AtanPositive.lo) = q11EdgeS005G010082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1501954572447 : Int) * 1099511627776 = (1501954572447 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082F04AtanPositive.hi) = q11EdgeS005G010082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082F04 : EV := ⟨⟨((3021278736027 : Rat) / 549755813888), ((6042557472063 : Rat) / 1099511627776)⟩, ⟨((1891918773641 : Rat) / 1099511627776), ((945959386821 : Rat) / 549755813888)⟩, ⟨((1501954572445 : Rat) / 1099511627776), ((1501954572447 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G010082F04AtU_exact : edge q11EdgeS005G010082F04U q11EdgeS005G010082Y = q11EdgeS005G010082F04 := by
  refine q11Edge082_exact q11EdgeS005G010082F04U q11EdgeS005G010082Y q11EdgeS005G010082F04LogArgument q11EdgeS005G010082F04AtanArgument q11EdgeS005G010082F04LogValue q11EdgeS005G010082F04AtanValue q11EdgeS005G010082F04
    q11EdgeS005G010082F04LogArgument_exact q11EdgeS005G010082F04AtanArgument_exact q11EdgeS005G010082F04LogValue_exact q11EdgeS005G010082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F04U = N3.frac (62348324861192230143781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (62348324861192230143781 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082F04LogValue.lo = N3.frac (1891918773641) (549755813888) := by simp only [q11EdgeS005G010082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082F04LogValue.hi = N3.frac (945959386821) (274877906944) := by simp only [q11EdgeS005G010082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1891918773641 : Int) * (1099511627776 : Int) = (1891918773641 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.lo) = N3.frac (1891918773641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (945959386821 : Int) * (549755813888 : Int) = (945959386821 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.hi) = N3.frac (945959386821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082F04AtanValue.lo = N3.frac (1501954572445) (1099511627776) := by simp only [q11EdgeS005G010082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082F04AtanValue.hi = N3.frac (1501954572447) (1099511627776) := by simp only [q11EdgeS005G010082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1891918773641 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (792407145865 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.lo) - (1 : Rat)) = N3.frac (792407145865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2505754334423454421694434770944000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (62348324861192230143781 : Int) * (792407145865 : Int) * (2505754334423454421694434770944000 : Int) = (9881051630544231477869544157923113 : Int) * 11394851455513409845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.lo) - (1 : Rat))) = N3.frac (9881051630544231477869544157923113) (2505754334423454421694434770944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (1501954572445 : Int) * (19576205737683237669487771648 : Int) = (30388729144916337018729296875 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082F04AtanValue.lo) = N3.frac (30388729144916337018729296875) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2505754334423454421694434770944000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2505754334423454421694434770944000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((9881051630544231477869544157923113 : Int) * 19576205737683237669487771648 + (30388729144916337018729296875 : Int) * 2505754334423454421694434770944000) * (2505754334423454421694434770944000 : Int) = (13770808961093522616266894157923113 : Int) * 2505754334423454421694434770944000 * 19576205737683237669487771648 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F04AtanValue.lo)) = N3.frac (13770808961093522616266894157923113) (2505754334423454421694434770944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((945959386821 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (396203572933 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.hi) - (1 : Rat)) = N3.frac (396203572933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (62348324861192230143781 : Int) * (396203572933 : Int) * (6264385836058636054236086927360000 : Int) = (24702629076391752857104456509879673 : Int) * 11394851455513409845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.hi) - (1 : Rat))) = N3.frac (24702629076391752857104456509879673) (6264385836058636054236086927360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (1501954572447 : Int) * (19576205737683237669487771648 : Int) = (30388729144956802595654765625 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082F04AtanValue.hi) = N3.frac (30388729144956802595654765625) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6264385836058636054236086927360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (481875833542972004172006686720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((24702629076391752857104456509879673 : Int) * 19576205737683237669487771648 + (30388729144956802595654765625 : Int) * 6264385836058636054236086927360000) * (481875833542972004172006686720000 : Int) = (2648232492521379206747229346913821 : Int) * 6264385836058636054236086927360000 * 19576205737683237669487771648 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F04AtanValue.hi)) = N3.frac (2648232492521379206747229346913821) (481875833542972004172006686720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2505754334423454421694434770944000 : Nat) := by decide +kernel
  have hInt79 : (6042557472054 : Int) * 2505754334423454421694434770944000 ≤ (13770808961093522616266894157923113 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (13770808961093522616266894157923113 : Int) * 1099511627776 < ((6042557472054 : Int)+1) * 2505754334423454421694434770944000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F04AtanValue.lo))) = N3.frac (6042557472054) 1099511627776 := root129_rdn_cert (6042557472054 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (481875833542972004172006686720000 : Nat) := by decide +kernel
  have hInt83 : ((6042557472063 : Int)-1) * 481875833542972004172006686720000 < (2648232492521379206747229346913821 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2648232492521379206747229346913821 : Int) * 1099511627776 ≤ (6042557472063 : Int) * 481875833542972004172006686720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F04AtanValue.hi))) = N3.frac (6042557472063) 1099511627776 := root129_rup_cert (6042557472063 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082F04.g.lo = N3.frac (3021278736027) (549755813888) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6042557472054 : Int) * 549755813888 = (3021278736027 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F04AtanValue.lo))) = q11EdgeS005G010082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082F04.g.hi = N3.frac (6042557472063) (1099511627776) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6042557472063 : Int) * 1099511627776 = (6042557472063 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F04AtanValue.hi))) = q11EdgeS005G010082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082F04.l.lo = N3.frac (1891918773641) (1099511627776) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1891918773641 : Int) * 1099511627776 = (1891918773641 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.lo) = q11EdgeS005G010082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082F04.l.hi = N3.frac (945959386821) (549755813888) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (945959386821 : Int) * 549755813888 = (945959386821 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F04LogValue.hi) = q11EdgeS005G010082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082F04.a.lo = N3.frac (1501954572445) (1099511627776) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1501954572445 : Int) * 1099511627776 = (1501954572445 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082F04AtanValue.lo = q11EdgeS005G010082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082F04.a.hi = N3.frac (1501954572447) (1099511627776) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1501954572447 : Int) * 1099511627776 = (1501954572447 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082F04AtanValue.hi = q11EdgeS005G010082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082F04_exact : edge (q11EdgeS005G010082X + frequencyEdge 4) q11EdgeS005G010082Y = q11EdgeS005G010082F04 := by
  rw [q11EdgeS005G010082F04U_exact]
  exact q11EdgeS005G010082F04AtU_exact

end Li2Lean.P0.Q11Data
end
