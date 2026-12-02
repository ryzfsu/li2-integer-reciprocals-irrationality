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

def q11EdgeS005G010082P04U : Rat := ((2525354719746828457531 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082P04LogArgument : Rat := ((174053619049836945341399056622556132670615961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082P04AtanArgument : Rat := ((2525354719746828457531 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082P04U_exact : q11EdgeS005G010082X - pinnedEdge 4 = q11EdgeS005G010082P04U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (24 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (2525354719746828457531 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 4) = N3.frac (2525354719746828457531) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P04U = N3.frac (2525354719746828457531) (11394851455513409845000) := by simp only [q11EdgeS005G010082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2525354719746828457531 : Int) * 11394851455513409845000 = (2525354719746828457531 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 4) = q11EdgeS005G010082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P04LogArgument_exact : q11EdgeS005G010082P04U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P04LogArgument := by
  have hBridge1 : q11EdgeS005G010082P04U = N3.frac (2525354719746828457531) (11394851455513409845000) := by simp only [q11EdgeS005G010082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2525354719746828457531 : Int) * (2525354719746828457531 : Int) * (129842639693216074863882738618942924025000000 : Int) = (6377416460547582500576556622556132670615961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P04U * q11EdgeS005G010082P04U) = N3.frac (6377416460547582500576556622556132670615961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04U ^ 2) = (q11EdgeS005G010082P04U * q11EdgeS005G010082P04U) := pow_two q11EdgeS005G010082P04U
  have hBridge8 : (q11EdgeS005G010082P04U ^ 2) = N3.frac (6377416460547582500576556622556132670615961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6377416460547582500576556622556132670615961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (174053619049836945341399056622556132670615961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P04U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (174053619049836945341399056622556132670615961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P04LogArgument = N3.frac (174053619049836945341399056622556132670615961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (174053619049836945341399056622556132670615961 : Int) * 129842639693216074863882738618942924025000000 = (174053619049836945341399056622556132670615961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P04U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P04AtanArgument_exact : q11EdgeS005G010082P04U / q11EdgeS005G010082Y = q11EdgeS005G010082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P04U = N3.frac (2525354719746828457531) (11394851455513409845000) := by simp only [q11EdgeS005G010082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2525354719746828457531 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (2525354719746828457531 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P04U / q11EdgeS005G010082Y) = N3.frac (2525354719746828457531) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P04AtanArgument = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2525354719746828457531 : Int) * 12948984616150000000000 = (2525354719746828457531 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P04U / q11EdgeS005G010082Y) = q11EdgeS005G010082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P04LogK : Int := 1
def q11EdgeS005G010082P04LogDown : Rat := ((23029556495 : Rat) / 34359738368)
def q11EdgeS005G010082P04LogUp : Rat := ((736945807841 : Rat) / 1099511627776)
def q11EdgeS005G010082P04LogY : Rat := ((-11330181873 : Rat) / 57389294863)
theorem q11EdgeS005G010082P04LogK_exact : logRed q11EdgeS005G010082P04LogArgument = q11EdgeS005G010082P04LogK := by
  have hBridge1 : q11EdgeS005G010082P04LogArgument = N3.frac (174053619049836945341399056622556132670615961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-63246344405803430465749948428220719755670359 : Int) * 174053619049836945341399056622556132670615961 + (84781510615558193286768470481322129293943640 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P04LogArgument.num = (174053619049836945341399056622556132670615961 : Int) ∧ q11EdgeS005G010082P04LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-63246344405803430465749948428220719755670359) (84781510615558193286768470481322129293943640) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 174053619049836945341399056622556132670615961 := by decide +kernel
  have hInt6 : (174053619049836945341399056622556132670615961 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 174053619049836945341399056622556132670615961 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (174053619049836945341399056622556132670615961 : Int) * 1 * (129842639693216074863882738618942924025000000 : Int) = (174053619049836945341399056622556132670615961 : Int) * 129842639693216074863882738618942924025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P04LogArgument / pow2z (0 : Int)) = N3.frac (174053619049836945341399056622556132670615961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 129842639693216074863882738618942924025000000 < (174053619049836945341399056622556132670615961 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G010082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 174053619049836945341399056622556132670615961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G010082P04LogArgument (0) he hBridge42
theorem q11EdgeS005G010082P04LogDown_exact : rdn (q11EdgeS005G010082P04LogArgument / pow2z q11EdgeS005G010082P04LogK) = q11EdgeS005G010082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogArgument = N3.frac (174053619049836945341399056622556132670615961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174053619049836945341399056622556132670615961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (174053619049836945341399056622556132670615961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P04LogArgument / pow2z q11EdgeS005G010082P04LogK) = N3.frac (174053619049836945341399056622556132670615961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : (736945807840 : Int) * 259685279386432149727765477237885848050000000 ≤ (174053619049836945341399056622556132670615961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174053619049836945341399056622556132670615961 : Int) * 1099511627776 < ((736945807840 : Int)+1) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P04LogArgument / pow2z q11EdgeS005G010082P04LogK)) = N3.frac (736945807840) 1099511627776 := root129_rdn_cert (736945807840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P04LogDown = N3.frac (23029556495) (34359738368) := by simp only [q11EdgeS005G010082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (736945807840 : Int) * 34359738368 = (23029556495 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P04LogArgument / pow2z q11EdgeS005G010082P04LogK)) = q11EdgeS005G010082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P04LogUp_exact : rup (q11EdgeS005G010082P04LogArgument / pow2z q11EdgeS005G010082P04LogK) = q11EdgeS005G010082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogArgument = N3.frac (174053619049836945341399056622556132670615961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174053619049836945341399056622556132670615961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (174053619049836945341399056622556132670615961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P04LogArgument / pow2z q11EdgeS005G010082P04LogK) = N3.frac (174053619049836945341399056622556132670615961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : ((736945807841 : Int)-1) * 259685279386432149727765477237885848050000000 < (174053619049836945341399056622556132670615961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174053619049836945341399056622556132670615961 : Int) * 1099511627776 ≤ (736945807841 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P04LogArgument / pow2z q11EdgeS005G010082P04LogK)) = N3.frac (736945807841) 1099511627776 := root129_rup_cert (736945807841 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P04LogUp = N3.frac (736945807841) (1099511627776) := by simp only [q11EdgeS005G010082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (736945807841 : Int) * 1099511627776 = (736945807841 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P04LogArgument / pow2z q11EdgeS005G010082P04LogK)) = q11EdgeS005G010082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P04LogY_exact : logCoordinate q11EdgeS005G010082P04LogDown = q11EdgeS005G010082P04LogY := by
  have hBridge1 : q11EdgeS005G010082P04LogDown = N3.frac (23029556495) (34359738368) := by simp only [q11EdgeS005G010082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((23029556495 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-11330181873 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P04LogDown - (1 : Rat)) = N3.frac (-11330181873) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((23029556495 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57389294863 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P04LogDown + (1 : Rat)) = N3.frac (57389294863) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-11330181873 : Int) * 34359738368 * (57389294863 : Int) = (-11330181873 : Int) * 34359738368 * (57389294863 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P04LogDown - (1 : Rat)) / (q11EdgeS005G010082P04LogDown + (1 : Rat))) = N3.frac (-11330181873) (57389294863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P04LogDown = ((q11EdgeS005G010082P04LogDown - (1 : Rat)) / (q11EdgeS005G010082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P04LogDown = N3.frac (-11330181873) (57389294863) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-11330181873 : Int) * 57389294863 = (-11330181873 : Int) * 57389294863 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P04LogDown = q11EdgeS005G010082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P04LogH0 : Rat := ((151185383573927592805860403938955107161293727442963591674922465073660356053523166527001932712664905404651154828 : Rat) / 149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865)
def q11EdgeS005G010082P04LogH1 : Rat := ((46390850412967792167414886129656017458255608168261226854573441265562195106307559785681441 : Rat) / 135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755)
def q11EdgeS005G010082P04LogH2 : Rat := ((2829891672364625998674588315523842237402113143534676739722421051488 : Rat) / 13754539706362253172147949965441235459451826272805098738847178834465)
def q11EdgeS005G010082P04LogH3 : Rat := ((123053473864758902973829832770564065496987511 : Rat) / 835245760116881394706317308088313428305622797)
def q11EdgeS005G010082P04LogH4 : Rat := ((37384200005073260169620 : Rat) / 326059585322363460688131)
def q11EdgeS005G010082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P04LogP1 : Rat := ((128373021275257788129 : Rat) / 3293531164872358188769)
def q11EdgeS005G010082P04LogP2 : Rat := ((16479632591337788707562185343669453320641 : Rat) / 10847347533985472658523601403744330237735361)
def q11EdgeS005G010082P04LogP3 : Rat := ((2115540225256237584119663562666291701609162260003255880470689 : Rat) / 35726077159382475771812857053094118076498250059234022698304360609)
def q11EdgeS005G010082P04LogP4 : Rat := ((271578290345482640869141216708391848517958156127451100941196266878243261556650881 : Rat) / 117664948523060714912521034579060369832507014274053535333620220627430145024361869800321)
def q11EdgeS005G010082P04LogP5 : Rat := ((34863325644418779815782630637077407088924459469337347648614746396761921175097660165564039933119191649 : Rat) / 387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849)
def q11EdgeS005G010082P04LogP6 : Rat := ((4475510444677212457789596660090178353070965715126743712876628871190406643036115675954846427915618150751919414024188134721 : Rat) / 1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881)
theorem q11EdgeS005G010082P04LogH6_exact : hsum (q11EdgeS005G010082P04LogY ^ 2) 6 0 = q11EdgeS005G010082P04LogH6 := by
  have hBridge1 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge8 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P04LogH5_exact : hsum (q11EdgeS005G010082P04LogY ^ 2) 5 1 = q11EdgeS005G010082P04LogH5 := by
  have hBridge1 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge8 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (128373021275257788129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3293531164872358188769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH6)) = q11EdgeS005G010082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 5 0 q11EdgeS005G010082P04LogH6 q11EdgeS005G010082P04LogH5 q11EdgeS005G010082P04LogH6_exact hBridge32
theorem q11EdgeS005G010082P04LogH4_exact : hsum (q11EdgeS005G010082P04LogY ^ 2) 4 2 = q11EdgeS005G010082P04LogH4 := by
  have hBridge1 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge8 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogH4 = N3.frac (37384200005073260169620) (326059585322363460688131) := by simp only [q11EdgeS005G010082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36228842813595940076459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (128373021275257788129 : Int) * (1 : Int) * (36228842813595940076459 : Int) = (128373021275257788129 : Int) * 3293531164872358188769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH5) = N3.frac (128373021275257788129) (36228842813595940076459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36228842813595940076459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (326059585322363460688131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36228842813595940076459 + (128373021275257788129 : Int) * 9) * (326059585322363460688131 : Int) = (37384200005073260169620 : Int) * 9 * 36228842813595940076459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH5)) = N3.frac (37384200005073260169620) (326059585322363460688131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326059585322363460688131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (326059585322363460688131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37384200005073260169620 : Int) * 326059585322363460688131 = (37384200005073260169620 : Int) * 326059585322363460688131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH5)) = q11EdgeS005G010082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 4 1 q11EdgeS005G010082P04LogH5 q11EdgeS005G010082P04LogH4 q11EdgeS005G010082P04LogH5_exact hBridge32
theorem q11EdgeS005G010082P04LogH3_exact : hsum (q11EdgeS005G010082P04LogY ^ 2) 3 3 = q11EdgeS005G010082P04LogH3 := by
  have hBridge1 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge8 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogH3 = N3.frac (123053473864758902973829832770564065496987511) (835245760116881394706317308088313428305622797) := by simp only [q11EdgeS005G010082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P04LogH4 = N3.frac (37384200005073260169620) (326059585322363460688131) := by simp only [q11EdgeS005G010082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (326059585322363460688131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (119320822873840199243759615441187632615088971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (128373021275257788129 : Int) * (37384200005073260169620 : Int) * (119320822873840199243759615441187632615088971 : Int) = (533235855845529104295745332768061840271220 : Int) * 3293531164872358188769 * 326059585322363460688131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH4) = N3.frac (533235855845529104295745332768061840271220) (119320822873840199243759615441187632615088971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (119320822873840199243759615441187632615088971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (835245760116881394706317308088313428305622797 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 119320822873840199243759615441187632615088971 + (533235855845529104295745332768061840271220 : Int) * 7) * (835245760116881394706317308088313428305622797 : Int) = (123053473864758902973829832770564065496987511 : Int) * 7 * 119320822873840199243759615441187632615088971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH4)) = N3.frac (123053473864758902973829832770564065496987511) (835245760116881394706317308088313428305622797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (835245760116881394706317308088313428305622797 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (835245760116881394706317308088313428305622797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (123053473864758902973829832770564065496987511 : Int) * 835245760116881394706317308088313428305622797 = (123053473864758902973829832770564065496987511 : Int) * 835245760116881394706317308088313428305622797 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH4)) = q11EdgeS005G010082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 3 2 q11EdgeS005G010082P04LogH4 q11EdgeS005G010082P04LogH3 q11EdgeS005G010082P04LogH4_exact hBridge32
theorem q11EdgeS005G010082P04LogH2_exact : hsum (q11EdgeS005G010082P04LogY ^ 2) 2 4 = q11EdgeS005G010082P04LogH2 := by
  have hBridge1 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge8 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogH2 = N3.frac (2829891672364625998674588315523842237402113143534676739722421051488) (13754539706362253172147949965441235459451826272805098738847178834465) := by simp only [q11EdgeS005G010082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P04LogH3 = N3.frac (123053473864758902973829832770564065496987511) (835245760116881394706317308088313428305622797) := by simp only [q11EdgeS005G010082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (835245760116881394706317308088313428305622797 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2750907941272450634429589993088247091890365254561019747769435766893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (128373021275257788129 : Int) * (123053473864758902973829832770564065496987511 : Int) * (2750907941272450634429589993088247091890365254561019747769435766893 : Int) = (15796746218435072848999664487119029102349577794731398390597056919 : Int) * 3293531164872358188769 * 835245760116881394706317308088313428305622797 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH3) = N3.frac (15796746218435072848999664487119029102349577794731398390597056919) (2750907941272450634429589993088247091890365254561019747769435766893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2750907941272450634429589993088247091890365254561019747769435766893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13754539706362253172147949965441235459451826272805098738847178834465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2750907941272450634429589993088247091890365254561019747769435766893 + (15796746218435072848999664487119029102349577794731398390597056919 : Int) * 5) * (13754539706362253172147949965441235459451826272805098738847178834465 : Int) = (2829891672364625998674588315523842237402113143534676739722421051488 : Int) * 5 * 2750907941272450634429589993088247091890365254561019747769435766893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH3)) = N3.frac (2829891672364625998674588315523842237402113143534676739722421051488) (13754539706362253172147949965441235459451826272805098738847178834465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13754539706362253172147949965441235459451826272805098738847178834465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13754539706362253172147949965441235459451826272805098738847178834465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2829891672364625998674588315523842237402113143534676739722421051488 : Int) * 13754539706362253172147949965441235459451826272805098738847178834465 = (2829891672364625998674588315523842237402113143534676739722421051488 : Int) * 13754539706362253172147949965441235459451826272805098738847178834465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH3)) = q11EdgeS005G010082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 2 3 q11EdgeS005G010082P04LogH3 q11EdgeS005G010082P04LogH2 q11EdgeS005G010082P04LogH3_exact hBridge32
theorem q11EdgeS005G010082P04LogH1_exact : hsum (q11EdgeS005G010082P04LogY ^ 2) 1 5 = q11EdgeS005G010082P04LogH1 := by
  have hBridge1 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge8 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogH1 = N3.frac (46390850412967792167414886129656017458255608168261226854573441265562195106307559785681441) (135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755) := by simp only [q11EdgeS005G010082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P04LogH2 = N3.frac (2829891672364625998674588315523842237402113143534676739722421051488) (13754539706362253172147949965441235459451826272805098738847178834465) := by simp only [q11EdgeS005G010082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13754539706362253172147949965441235459451826272805098738847178834465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45301005181378375241320598312938242385515200495510611103443784941560605834379319873123585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (128373021275257788129 : Int) * (2829891672364625998674588315523842237402113143534676739722421051488 : Int) * (45301005181378375241320598312938242385515200495510611103443784941560605834379319873123585 : Int) = (363281743863138975364762605572591690913469224250205250376552108000529757309413304185952 : Int) * 3293531164872358188769 * 13754539706362253172147949965441235459451826272805098738847178834465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH2) = N3.frac (363281743863138975364762605572591690913469224250205250376552108000529757309413304185952) (45301005181378375241320598312938242385515200495510611103443784941560605834379319873123585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45301005181378375241320598312938242385515200495510611103443784941560605834379319873123585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45301005181378375241320598312938242385515200495510611103443784941560605834379319873123585 + (363281743863138975364762605572591690913469224250205250376552108000529757309413304185952 : Int) * 3) * (135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755 : Int) = (46390850412967792167414886129656017458255608168261226854573441265562195106307559785681441 : Int) * 3 * 45301005181378375241320598312938242385515200495510611103443784941560605834379319873123585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH2)) = N3.frac (46390850412967792167414886129656017458255608168261226854573441265562195106307559785681441) (135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46390850412967792167414886129656017458255608168261226854573441265562195106307559785681441 : Int) * 135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755 = (46390850412967792167414886129656017458255608168261226854573441265562195106307559785681441 : Int) * 135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH2)) = q11EdgeS005G010082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 1 4 q11EdgeS005G010082P04LogH2 q11EdgeS005G010082P04LogH1 q11EdgeS005G010082P04LogH2_exact hBridge32
theorem q11EdgeS005G010082P04LogH0_exact : hsum (q11EdgeS005G010082P04LogY ^ 2) 0 6 = q11EdgeS005G010082P04LogH0 := by
  have hBridge1 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge8 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P04LogH0 = N3.frac (151185383573927592805860403938955107161293727442963591674922465073660356053523166527001932712664905404651154828) (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865) := by simp only [q11EdgeS005G010082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P04LogH1 = N3.frac (46390850412967792167414886129656017458255608168261226854573441265562195106307559785681441) (135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755) := by simp only [q11EdgeS005G010082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (128373021275257788129 : Int) * (46390850412967792167414886129656017458255608168261226854573441265562195106307559785681441 : Int) * (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 : Int) = (1985111209013738643442669127784711025287510229308805767864403628496021213244887309823402015933787911555137963 : Int) * 3293531164872358188769 * 135903015544135125723961794938814727156545601486531833310331354824681817503137959619370755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH1) = N3.frac (1985111209013738643442669127784711025287510229308805767864403628496021213244887309823402015933787911555137963) (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 + (1985111209013738643442669127784711025287510229308805767864403628496021213244887309823402015933787911555137963 : Int) * 1) * (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 : Int) = (151185383573927592805860403938955107161293727442963591674922465073660356053523166527001932712664905404651154828 : Int) * 1 * 149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH1)) = N3.frac (151185383573927592805860403938955107161293727442963591674922465073660356053523166527001932712664905404651154828) (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (151185383573927592805860403938955107161293727442963591674922465073660356053523166527001932712664905404651154828 : Int) * 149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 = (151185383573927592805860403938955107161293727442963591674922465073660356053523166527001932712664905404651154828 : Int) * 149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P04LogY ^ 2) * q11EdgeS005G010082P04LogH1)) = q11EdgeS005G010082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 0 5 q11EdgeS005G010082P04LogH1 q11EdgeS005G010082P04LogH0 q11EdgeS005G010082P04LogH1_exact hBridge32
theorem q11EdgeS005G010082P04LogP0_exact : (q11EdgeS005G010082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P04LogP0 := by
  have hBridge1 : q11EdgeS005G010082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P04LogP1_exact : (q11EdgeS005G010082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P04LogP1 := by
  have hBridge1 : q11EdgeS005G010082P04LogP1 = N3.frac (128373021275257788129) (3293531164872358188769) := by simp only [q11EdgeS005G010082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge10 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (128373021275257788129 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 1 * 3293531164872358188769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P04LogP0 * (q11EdgeS005G010082P04LogY ^ 2)) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (128373021275257788129 : Int) * 3293531164872358188769 = (128373021275257788129 : Int) * 3293531164872358188769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P04LogP0 * (q11EdgeS005G010082P04LogY ^ 2)) = q11EdgeS005G010082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 0 q11EdgeS005G010082P04LogP0 q11EdgeS005G010082P04LogP1 q11EdgeS005G010082P04LogP0_exact hBridge19
theorem q11EdgeS005G010082P04LogP2_exact : (q11EdgeS005G010082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P04LogP2 := by
  have hBridge1 : q11EdgeS005G010082P04LogP2 = N3.frac (16479632591337788707562185343669453320641) (10847347533985472658523601403744330237735361) := by simp only [q11EdgeS005G010082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P04LogP1 = N3.frac (128373021275257788129) (3293531164872358188769) := by simp only [q11EdgeS005G010082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge10 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge9.trans hBridge8
  have hInt11 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10847347533985472658523601403744330237735361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (128373021275257788129 : Int) * (128373021275257788129 : Int) * (10847347533985472658523601403744330237735361 : Int) = (16479632591337788707562185343669453320641 : Int) * 3293531164872358188769 * 3293531164872358188769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P04LogP1 * (q11EdgeS005G010082P04LogY ^ 2)) = N3.frac (16479632591337788707562185343669453320641) (10847347533985472658523601403744330237735361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10847347533985472658523601403744330237735361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10847347533985472658523601403744330237735361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16479632591337788707562185343669453320641 : Int) * 10847347533985472658523601403744330237735361 = (16479632591337788707562185343669453320641 : Int) * 10847347533985472658523601403744330237735361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P04LogP1 * (q11EdgeS005G010082P04LogY ^ 2)) = q11EdgeS005G010082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 1 q11EdgeS005G010082P04LogP1 q11EdgeS005G010082P04LogP2 q11EdgeS005G010082P04LogP1_exact hBridge19
theorem q11EdgeS005G010082P04LogP3_exact : (q11EdgeS005G010082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P04LogP3 := by
  have hBridge1 : q11EdgeS005G010082P04LogP3 = N3.frac (2115540225256237584119663562666291701609162260003255880470689) (35726077159382475771812857053094118076498250059234022698304360609) := by simp only [q11EdgeS005G010082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P04LogP2 = N3.frac (16479632591337788707562185343669453320641) (10847347533985472658523601403744330237735361) := by simp only [q11EdgeS005G010082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge10 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge9.trans hBridge8
  have hInt11 : (10847347533985472658523601403744330237735361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35726077159382475771812857053094118076498250059234022698304360609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16479632591337788707562185343669453320641 : Int) * (128373021275257788129 : Int) * (35726077159382475771812857053094118076498250059234022698304360609 : Int) = (2115540225256237584119663562666291701609162260003255880470689 : Int) * 10847347533985472658523601403744330237735361 * 3293531164872358188769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P04LogP2 * (q11EdgeS005G010082P04LogY ^ 2)) = N3.frac (2115540225256237584119663562666291701609162260003255880470689) (35726077159382475771812857053094118076498250059234022698304360609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35726077159382475771812857053094118076498250059234022698304360609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35726077159382475771812857053094118076498250059234022698304360609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2115540225256237584119663562666291701609162260003255880470689 : Int) * 35726077159382475771812857053094118076498250059234022698304360609 = (2115540225256237584119663562666291701609162260003255880470689 : Int) * 35726077159382475771812857053094118076498250059234022698304360609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P04LogP2 * (q11EdgeS005G010082P04LogY ^ 2)) = q11EdgeS005G010082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 2 q11EdgeS005G010082P04LogP2 q11EdgeS005G010082P04LogP3 q11EdgeS005G010082P04LogP2_exact hBridge19
theorem q11EdgeS005G010082P04LogP4_exact : (q11EdgeS005G010082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P04LogP4 := by
  have hBridge1 : q11EdgeS005G010082P04LogP4 = N3.frac (271578290345482640869141216708391848517958156127451100941196266878243261556650881) (117664948523060714912521034579060369832507014274053535333620220627430145024361869800321) := by simp only [q11EdgeS005G010082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P04LogP3 = N3.frac (2115540225256237584119663562666291701609162260003255880470689) (35726077159382475771812857053094118076498250059234022698304360609) := by simp only [q11EdgeS005G010082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge10 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge9.trans hBridge8
  have hInt11 : (35726077159382475771812857053094118076498250059234022698304360609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (117664948523060714912521034579060369832507014274053535333620220627430145024361869800321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2115540225256237584119663562666291701609162260003255880470689 : Int) * (128373021275257788129 : Int) * (117664948523060714912521034579060369832507014274053535333620220627430145024361869800321 : Int) = (271578290345482640869141216708391848517958156127451100941196266878243261556650881 : Int) * 35726077159382475771812857053094118076498250059234022698304360609 * 3293531164872358188769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P04LogP3 * (q11EdgeS005G010082P04LogY ^ 2)) = N3.frac (271578290345482640869141216708391848517958156127451100941196266878243261556650881) (117664948523060714912521034579060369832507014274053535333620220627430145024361869800321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (117664948523060714912521034579060369832507014274053535333620220627430145024361869800321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (117664948523060714912521034579060369832507014274053535333620220627430145024361869800321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (271578290345482640869141216708391848517958156127451100941196266878243261556650881 : Int) * 117664948523060714912521034579060369832507014274053535333620220627430145024361869800321 = (271578290345482640869141216708391848517958156127451100941196266878243261556650881 : Int) * 117664948523060714912521034579060369832507014274053535333620220627430145024361869800321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P04LogP3 * (q11EdgeS005G010082P04LogY ^ 2)) = q11EdgeS005G010082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 3 q11EdgeS005G010082P04LogP3 q11EdgeS005G010082P04LogP4 q11EdgeS005G010082P04LogP3_exact hBridge19
theorem q11EdgeS005G010082P04LogP5_exact : (q11EdgeS005G010082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P04LogP5 := by
  have hBridge1 : q11EdgeS005G010082P04LogP5 = N3.frac (34863325644418779815782630637077407088924459469337347648614746396761921175097660165564039933119191649) (387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849) := by simp only [q11EdgeS005G010082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P04LogP4 = N3.frac (271578290345482640869141216708391848517958156127451100941196266878243261556650881) (117664948523060714912521034579060369832507014274053535333620220627430145024361869800321) := by simp only [q11EdgeS005G010082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge10 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge9.trans hBridge8
  have hInt11 : (117664948523060714912521034579060369832507014274053535333620220627430145024361869800321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (271578290345482640869141216708391848517958156127451100941196266878243261556650881 : Int) * (128373021275257788129 : Int) * (387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849 : Int) = (34863325644418779815782630637077407088924459469337347648614746396761921175097660165564039933119191649 : Int) * 117664948523060714912521034579060369832507014274053535333620220627430145024361869800321 * 3293531164872358188769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P04LogP4 * (q11EdgeS005G010082P04LogY ^ 2)) = N3.frac (34863325644418779815782630637077407088924459469337347648614746396761921175097660165564039933119191649) (387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34863325644418779815782630637077407088924459469337347648614746396761921175097660165564039933119191649 : Int) * 387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849 = (34863325644418779815782630637077407088924459469337347648614746396761921175097660165564039933119191649 : Int) * 387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P04LogP4 * (q11EdgeS005G010082P04LogY ^ 2)) = q11EdgeS005G010082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 4 q11EdgeS005G010082P04LogP4 q11EdgeS005G010082P04LogP5 q11EdgeS005G010082P04LogP4_exact hBridge19
theorem q11EdgeS005G010082P04LogP6_exact : (q11EdgeS005G010082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P04LogP6 := by
  have hBridge1 : q11EdgeS005G010082P04LogP6 = N3.frac (4475510444677212457789596660090178353070965715126743712876628871190406643036115675954846427915618150751919414024188134721) (1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881) := by simp only [q11EdgeS005G010082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P04LogP5 = N3.frac (34863325644418779815782630637077407088924459469337347648614746396761921175097660165564039933119191649) (387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849) := by simp only [q11EdgeS005G010082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge10 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge9.trans hBridge8
  have hInt11 : (387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34863325644418779815782630637077407088924459469337347648614746396761921175097660165564039933119191649 : Int) * (128373021275257788129 : Int) * (1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881 : Int) = (4475510444677212457789596660090178353070965715126743712876628871190406643036115675954846427915618150751919414024188134721 : Int) * 387533174973802218603682428080962067885730434321181262096254705052374895689034491473190988822678227254794849 * 3293531164872358188769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P04LogP5 * (q11EdgeS005G010082P04LogY ^ 2)) = N3.frac (4475510444677212457789596660090178353070965715126743712876628871190406643036115675954846427915618150751919414024188134721) (1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4475510444677212457789596660090178353070965715126743712876628871190406643036115675954846427915618150751919414024188134721 : Int) * 1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881 = (4475510444677212457789596660090178353070965715126743712876628871190406643036115675954846427915618150751919414024188134721 : Int) * 1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P04LogP5 * (q11EdgeS005G010082P04LogY ^ 2)) = q11EdgeS005G010082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04LogY ^ 2) 5 q11EdgeS005G010082P04LogP5 q11EdgeS005G010082P04LogP6 q11EdgeS005G010082P04LogP5_exact hBridge19
def q11EdgeS005G010082P04LogPositive : QI := ⟨((161100527549 : Rat) / 549755813888), ((322201058269 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P04LogPositive_exact : logPos q11EdgeS005G010082P04LogArgument q11EdgeS005G010082P04LogK = q11EdgeS005G010082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P04LogArgument q11EdgeS005G010082P04LogK q11EdgeS005G010082P04LogDown q11EdgeS005G010082P04LogUp q11EdgeS005G010082P04LogY q11EdgeS005G010082P04LogH0 q11EdgeS005G010082P04LogP6 q11EdgeS005G010082P04LogPositive
    q11EdgeS005G010082P04LogDown_exact q11EdgeS005G010082P04LogUp_exact q11EdgeS005G010082P04LogY_exact q11EdgeS005G010082P04LogH0_exact q11EdgeS005G010082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P04LogDown = N3.frac (23029556495) (34359738368) := by simp only [q11EdgeS005G010082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P04LogUp = N3.frac (736945807841) (1099511627776) := by simp only [q11EdgeS005G010082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P04LogY = N3.frac (-11330181873) (57389294863) := by simp only [q11EdgeS005G010082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P04LogH0 = N3.frac (151185383573927592805860403938955107161293727442963591674922465073660356053523166527001932712664905404651154828) (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865) := by simp only [q11EdgeS005G010082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P04LogP6 = N3.frac (4475510444677212457789596660090178353070965715126743712876628871190406643036115675954846427915618150751919414024188134721) (1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881) := by simp only [q11EdgeS005G010082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 34359738368 < (23029556495 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57389294863 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-11330181873 : Int) * 1 < (0 : Int) * 57389294863 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082P04LogY) = N3.frac (11330181873) (57389294863) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11330181873) (57389294863))
  have hInt18 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-11330181873 : Int) * (151185383573927592805860403938955107161293727442963591674922465073660356053523166527001932712664905404651154828 : Int) * (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 : Int) = (-1712957892431866367423484756877606953719662677902868727794180222458062175916353999169797663057001628739038244320722032844 : Int) * 57389294863 * 149200272364913854162417734811170396136006217213654785907058061445164334840278279217178530696731117493096016865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0) = N3.frac (-1712957892431866367423484756877606953719662677902868727794180222458062175916353999169797663057001628739038244320722032844) (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1712957892431866367423484756877606953719662677902868727794180222458062175916353999169797663057001628739038244320722032844 : Int) * (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 : Int) = (-3425915784863732734846969513755213907439325355805737455588360444916124351832707998339595326114003257478076488641444065688 : Int) * 1 * 8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) = N3.frac (-3425915784863732734846969513755213907439325355805737455588360444916124351832707998339595326114003257478076488641444065688) (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (73248975090646152234953034608553520545452225422116083629065968294141963664544505232257476349790805644450393752792792501988049701340132324303 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11330181873 : Int) * (4475510444677212457789596660090178353070965715126743712876628871190406643036115675954846427915618150751919414024188134721 : Int) * (73248975090646152234953034608553520545452225422116083629065968294141963664544505232257476349790805644450393752792792501988049701340132324303 : Int) = (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433 : Int) * 57389294863 * 1276352589198150229151614704490179484877916950371854294951872238586455197801068428023098227447388276938104705647858841544310850881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) = N3.frac (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433) (73248975090646152234953034608553520545452225422116083629065968294141963664544505232257476349790805644450393752792792501988049701340132324303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (57389294863 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-11330181873 : Int) * (-11330181873 : Int) * (3293531164872358188769 : Int) = (128373021275257788129 : Int) * 57389294863 * 57389294863 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) = N3.frac (128373021275257788129) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082P04LogY ^ 2) = (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogY) := pow_two q11EdgeS005G010082P04LogY
  have hBridge39 : (q11EdgeS005G010082P04LogY ^ 2) = N3.frac (128373021275257788129) (3293531164872358188769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3293531164872358188769 - (128373021275257788129 : Int) * 1) * (3293531164872358188769 : Int) = (3165158143597100400640 : Int) * 1 * 3293531164872358188769 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2)) = N3.frac (3165158143597100400640) (3293531164872358188769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (73248975090646152234953034608553520545452225422116083629065968294141963664544505232257476349790805644450393752792792501988049701340132324303 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3293531164872358188769 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (70393926279208301495186574543728545888875205044585712776927579542353735471140658802102681483971556488372854896656270405395936917726093639680 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3165158143597100400640 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433 : Int) * 3293531164872358188769 * (70393926279208301495186574543728545888875205044585712776927579542353735471140658802102681483971556488372854896656270405395936917726093639680 : Int) = (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433 : Int) * 73248975090646152234953034608553520545452225422116083629065968294141963664544505232257476349790805644450393752792792501988049701340132324303 * (3165158143597100400640 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))) = N3.frac (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433) (70393926279208301495186574543728545888875205044585712776927579542353735471140658802102681483971556488372854896656270405395936917726093639680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (70393926279208301495186574543728545888875205044585712776927579542353735471140658802102681483971556488372854896656270405395936917726093639680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433 : Int) * (35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840 : Int) = (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433 : Int) * 1 * 70393926279208301495186574543728545888875205044585712776927579542353735471140658802102681483971556488372854896656270405395936917726093639680 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2)))) = N3.frac (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433) (35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G010082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G010082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((736945807841 : Int) * 34359738368 - (23029556495 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082P04LogUp - q11EdgeS005G010082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (736945807840 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (23029556495 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 34359738368 * (736945807840 : Int) = (1 : Int) * 1099511627776 * (23029556495 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P04LogUp - q11EdgeS005G010082P04LogDown) / q11EdgeS005G010082P04LogDown) = N3.frac (1) (736945807840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3425915784863732734846969513755213907439325355805737455588360444916124351832707998339595326114003257478076488641444065688 : Int) * 35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840 - (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433 : Int) * 8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495) * (246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880 : Int) = (-98577866225315662995996365106268389115595870552528122670739288255586281422733973643178519247144862391509295083535507372915202879397940761943 : Int) * 8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 * 35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) = N3.frac (-98577866225315662995996365106268389115595870552528122670739288255586281422733973643178519247144862391509295083535507372915202879397940761943) (246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (23496507833216577075305272188477507649523088231663703414845135536025817313098173695312441367521328707628726209478087083710267945484288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-98577866225315662995996365106268389115595870552528122670739288255586281422733973643178519247144862391509295083535507372915202879397940761943 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880) * (23496507833216577075305272188477507649523088231663703414845135536025817313098173695312441367521328707628726209478087083710267945484288000000000000000000000 : Int) = (6885420239077272583307134305048022803337872729644310575646006241181571009762328986728472469386589343743361922333603261265564903400458844851024253019205721 : Int) * 246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) + ((q11EdgeS005G010082P04LogK : Rat) * L2.lo)) = N3.frac (6885420239077272583307134305048022803337872729644310575646006241181571009762328986728472469386589343743361922333603261265564903400458844851024253019205721) (23496507833216577075305272188477507649523088231663703414845135536025817313098173695312441367521328707628726209478087083710267945484288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3425915784863732734846969513755213907439325355805737455588360444916124351832707998339595326114003257478076488641444065688 : Int) * 35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840 + (50708347312703921925417465726135081321301649628133513513151497121709997278426579516034742964068337945239178664733638387557556112433 : Int) * 8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495) * (246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880 : Int) = (-98577865515398800618141458150423868949704732054305027876870099071465321718794011745206406022658460894552563850187006066644265453592155187881 : Int) * 8562498424389951512120771276058797489985776650875660778311292001137707917639994174968903513067798932038784678636305864495 * 35196963139604150747593287271864272944437602522292856388463789771176867735570329401051340741985778244186427448328135202697968458863046819840 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) = N3.frac (-98577865515398800618141458150423868949704732054305027876870099071465321718794011745206406022658460894552563850187006066644265453592155187881) (246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (736945807840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (22398067452475368657559364627549991873733019786913635883567866218021643104453845982487216835809131609936817467117904219898707201094666158080 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-98577865515398800618141458150423868949704732054305027876870099071465321718794011745206406022658460894552563850187006066644265453592155187881 : Int) * 736945807840 + (1 : Int) * 246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880) * (22398067452475368657559364627549991873733019786913635883567866218021643104453845982487216835809131609936817467117904219898707201094666158080 : Int) = (-8961624137733134229165912418224000929119464299984278734078545062029709490756155736920694732239098145450558940889884595481438344073452924059 : Int) * 246378741977229055233153010903049910611063217656049994719246528398238074148992305807359385193900447709304992138296946418885779212041327738880 * 736945807840 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) + ((q11EdgeS005G010082P04LogUp - q11EdgeS005G010082P04LogDown) / q11EdgeS005G010082P04LogDown)) = N3.frac (-8961624137733134229165912418224000929119464299984278734078545062029709490756155736920694732239098145450558940889884595481438344073452924059) (22398067452475368657559364627549991873733019786913635883567866218021643104453845982487216835809131609936817467117904219898707201094666158080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22398067452475368657559364627549991873733019786913635883567866218021643104453845982487216835809131609936817467117904219898707201094666158080 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2136046166656052461391388380770682513593008021060336674076830503275074301190743063210221942501938973420793291770735189428206176862208000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8961624137733134229165912418224000929119464299984278734078545062029709490756155736920694732239098145450558940889884595481438344073452924059 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 22398067452475368657559364627549991873733019786913635883567866218021643104453845982487216835809131609936817467117904219898707201094666158080) * (2136046166656052461391388380770682513593008021060336674076830503275074301190743063210221942501938973420793291770735189428206176862208000000000000000000000 : Int) = (625947300619282187015848366635773082567068001289361022326488687293725421649420875734217060672230271204262653954848211489388690672862754134247189006378069 : Int) * 22398067452475368657559364627549991873733019786913635883567866218021643104453845982487216835809131609936817467117904219898707201094666158080 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) + ((q11EdgeS005G010082P04LogUp - q11EdgeS005G010082P04LogDown) / q11EdgeS005G010082P04LogDown)) + ((q11EdgeS005G010082P04LogK : Rat) * L2.hi)) = N3.frac (625947300619282187015848366635773082567068001289361022326488687293725421649420875734217060672230271204262653954848211489388690672862754134247189006378069) (2136046166656052461391388380770682513593008021060336674076830503275074301190743063210221942501938973420793291770735189428206176862208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23496507833216577075305272188477507649523088231663703414845135536025817313098173695312441367521328707628726209478087083710267945484288000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (322201055098 : Int) * 23496507833216577075305272188477507649523088231663703414845135536025817313098173695312441367521328707628726209478087083710267945484288000000000000000000000 ≤ (6885420239077272583307134305048022803337872729644310575646006241181571009762328986728472469386589343743361922333603261265564903400458844851024253019205721 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6885420239077272583307134305048022803337872729644310575646006241181571009762328986728472469386589343743361922333603261265564903400458844851024253019205721 : Int) * 1099511627776 < ((322201055098 : Int)+1) * 23496507833216577075305272188477507649523088231663703414845135536025817313098173695312441367521328707628726209478087083710267945484288000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) + ((q11EdgeS005G010082P04LogK : Rat) * L2.lo))) = N3.frac (322201055098) 1099511627776 := root129_rdn_cert (322201055098 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2136046166656052461391388380770682513593008021060336674076830503275074301190743063210221942501938973420793291770735189428206176862208000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((322201058269 : Int)-1) * 2136046166656052461391388380770682513593008021060336674076830503275074301190743063210221942501938973420793291770735189428206176862208000000000000000000000 < (625947300619282187015848366635773082567068001289361022326488687293725421649420875734217060672230271204262653954848211489388690672862754134247189006378069 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (625947300619282187015848366635773082567068001289361022326488687293725421649420875734217060672230271204262653954848211489388690672862754134247189006378069 : Int) * 1099511627776 ≤ (322201058269 : Int) * 2136046166656052461391388380770682513593008021060336674076830503275074301190743063210221942501938973420793291770735189428206176862208000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) + ((q11EdgeS005G010082P04LogUp - q11EdgeS005G010082P04LogDown) / q11EdgeS005G010082P04LogDown)) + ((q11EdgeS005G010082P04LogK : Rat) * L2.hi))) = N3.frac (322201058269) 1099511627776 := root129_rup_cert (322201058269 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082P04LogPositive.lo = N3.frac (161100527549) (549755813888) := by simp only [q11EdgeS005G010082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082P04LogPositive.hi = N3.frac (322201058269) (1099511627776) := by simp only [q11EdgeS005G010082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (322201055098 : Int) * 549755813888 = (161100527549 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) + ((q11EdgeS005G010082P04LogK : Rat) * L2.lo))) = q11EdgeS005G010082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (322201058269 : Int) * 1099511627776 = (322201058269 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082P04LogY * q11EdgeS005G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P04LogY) * q11EdgeS005G010082P04LogP6) / ((1 : Rat) - (q11EdgeS005G010082P04LogY ^ 2))))) + ((q11EdgeS005G010082P04LogUp - q11EdgeS005G010082P04LogDown) / q11EdgeS005G010082P04LogDown)) + ((q11EdgeS005G010082P04LogK : Rat) * L2.hi))) = q11EdgeS005G010082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082P04LogValue : QI := ⟨((161100527549 : Rat) / 549755813888), ((322201058269 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P04LogValue_exact : logI q11EdgeS005G010082P04LogArgument = q11EdgeS005G010082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P04LogArgument q11EdgeS005G010082P04LogK q11EdgeS005G010082P04LogPositive q11EdgeS005G010082P04LogValue q11EdgeS005G010082P04LogK_exact q11EdgeS005G010082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P04LogArgument = N3.frac (174053619049836945341399056622556132670615961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (174053619049836945341399056622556132670615961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P04LogPositive.lo = N3.frac (161100527549) (549755813888) := by simp only [q11EdgeS005G010082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P04LogPositive.hi = N3.frac (322201058269) (1099511627776) := by simp only [q11EdgeS005G010082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P04LogValue.lo = N3.frac (161100527549) (549755813888) := by simp only [q11EdgeS005G010082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P04LogValue.hi = N3.frac (322201058269) (1099511627776) := by simp only [q11EdgeS005G010082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (161100527549 : Int) * 549755813888 = (161100527549 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P04LogPositive.lo = q11EdgeS005G010082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (322201058269 : Int) * 1099511627776 = (322201058269 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P04LogPositive.hi = q11EdgeS005G010082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P04AtanMagnitude : Rat := ((2525354719746828457531 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P04AtanReduced : Rat := ((2525354719746828457531 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P04AtanRatio : Rat := ((-2847565737162686169876 : Rat) / 54321293184346828457531)
def q11EdgeS005G010082P04AtanDown : Rat := ((-14409320247 : Rat) / 274877906944)
def q11EdgeS005G010082P04AtanUp : Rat := ((-57637280987 : Rat) / 1099511627776)
def q11EdgeS005G010082P04AtanIndex : Nat := 1
theorem q11EdgeS005G010082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P04AtanArgument = q11EdgeS005G010082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P04AtanArgument = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12948984616150000000000 ≤ (2525354719746828457531 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P04AtanMagnitude = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2525354719746828457531 : Int) * 12948984616150000000000 = (2525354719746828457531 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P04AtanArgument = q11EdgeS005G010082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P04AtanMagnitude = q11EdgeS005G010082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P04AtanMagnitude = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2525354719746828457531 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P04AtanReduced = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2525354719746828457531 : Int) * 12948984616150000000000 = (2525354719746828457531 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P04AtanMagnitude = q11EdgeS005G010082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P04AtanIndex_exact : atIdx q11EdgeS005G010082P04AtanReduced = q11EdgeS005G010082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P04AtanReduced = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 12948984616150000000000 ≤ (2525354719746828457531 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (2525354719746828457531 : Int) * 8 < (3 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G010082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G010082P04AtanIndex]
theorem q11EdgeS005G010082P04AtanRatio_exact : (q11EdgeS005G010082P04AtanReduced - (q11EdgeS005G010082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P04AtanReduced * ((q11EdgeS005G010082P04AtanIndex : Rat) / 4)) = q11EdgeS005G010082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P04AtanReduced = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G010082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G010082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2525354719746828457531 : Int) * 4 - (1 : Int) * 12948984616150000000000) * (12948984616150000000000 : Int) = (-711891434290671542469 : Int) * 12948984616150000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P04AtanReduced - ((q11EdgeS005G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-711891434290671542469) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2525354719746828457531 : Int) * (1 : Int) * (51795938464600000000000 : Int) = (2525354719746828457531 : Int) * 12948984616150000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P04AtanReduced * ((q11EdgeS005G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2525354719746828457531) (51795938464600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 51795938464600000000000 + (2525354719746828457531 : Int) * 1) * (51795938464600000000000 : Int) = (54321293184346828457531 : Int) * 1 * 51795938464600000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P04AtanReduced * ((q11EdgeS005G010082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (54321293184346828457531) (51795938464600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51795938464600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54321293184346828457531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54321293184346828457531 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-711891434290671542469 : Int) * 51795938464600000000000 * (54321293184346828457531 : Int) = (-2847565737162686169876 : Int) * 12948984616150000000000 * (54321293184346828457531 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P04AtanReduced - ((q11EdgeS005G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P04AtanReduced * ((q11EdgeS005G010082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2847565737162686169876) (54321293184346828457531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P04AtanRatio = N3.frac (-2847565737162686169876) (54321293184346828457531) := by simp only [q11EdgeS005G010082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (54321293184346828457531 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (54321293184346828457531 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2847565737162686169876 : Int) * 54321293184346828457531 = (-2847565737162686169876 : Int) * 54321293184346828457531 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P04AtanReduced - ((q11EdgeS005G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P04AtanReduced * ((q11EdgeS005G010082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P04AtanDown_exact : rdn q11EdgeS005G010082P04AtanRatio = q11EdgeS005G010082P04AtanDown := by
  have hBridge1 : q11EdgeS005G010082P04AtanRatio = N3.frac (-2847565737162686169876) (54321293184346828457531) := by simp only [q11EdgeS005G010082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (54321293184346828457531 : Nat) := by decide +kernel
  have hInt3 : (-57637280988 : Int) * 54321293184346828457531 ≤ (-2847565737162686169876 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2847565737162686169876 : Int) * 1099511627776 < ((-57637280988 : Int)+1) * 54321293184346828457531 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P04AtanRatio) = N3.frac (-57637280988) 1099511627776 := root129_rdn_cert (-57637280988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-57637280988 : Int) * 274877906944 = (-14409320247 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P04AtanRatio) = q11EdgeS005G010082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P04AtanUp_exact : rup q11EdgeS005G010082P04AtanRatio = q11EdgeS005G010082P04AtanUp := by
  have hBridge1 : q11EdgeS005G010082P04AtanRatio = N3.frac (-2847565737162686169876) (54321293184346828457531) := by simp only [q11EdgeS005G010082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (54321293184346828457531 : Nat) := by decide +kernel
  have hInt3 : ((-57637280987 : Int)-1) * 54321293184346828457531 < (-2847565737162686169876 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2847565737162686169876 : Int) * 1099511627776 ≤ (-57637280987 : Int) * 54321293184346828457531 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P04AtanRatio) = N3.frac (-57637280987) 1099511627776 := root129_rup_cert (-57637280987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P04AtanUp = N3.frac (-57637280987) (1099511627776) := by simp only [q11EdgeS005G010082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-57637280987 : Int) * 1099511627776 = (-57637280987 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P04AtanRatio) = q11EdgeS005G010082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P04AtanH0 : Rat := ((135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851 : Rat) / (55 * 2 ^ 380))
def q11EdgeS005G010082P04AtanH1 : Rat := ((1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943 : Rat) / (165 * 2 ^ 304))
def q11EdgeS005G010082P04AtanH2 : Rat := ((4735657015827089998013970602459056324109117467817988351050175312976331 : Rat) / (55 * 2 ^ 228))
def q11EdgeS005G010082P04AtanH3 : Rat := ((62664980975912649573395162916773390689376616551 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G010082P04AtanH4 : Rat := ((829267844395232120341415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G010082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P04AtanP1 : Rat := ((207628509980604141009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G010082P04AtanP2 : Rat := ((43109598156765833395433332525998755538081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G010082P04AtanP3 : Rat := ((8950781631151888719794760019563234213210520585451900593263729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G010082P04AtanP4 : Rat := ((1858437453237828140199738522157022494669789813274367710174336259393897467841162561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G010082P04AtanP5 : Rat := ((385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G010082P04AtanP6 : Rat := ((80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G010082P04AtanH6_exact : hsum (-q11EdgeS005G010082P04AtanDown ^ 2) 6 0 = q11EdgeS005G010082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge8 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (-207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P04AtanH5_exact : hsum (-q11EdgeS005G010082P04AtanDown ^ 2) 5 1 = q11EdgeS005G010082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge8 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (-207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-207628509980604141009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH6)) = q11EdgeS005G010082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P04AtanDown ^ 2) 5 0 q11EdgeS005G010082P04AtanH6 q11EdgeS005G010082P04AtanH5 q11EdgeS005G010082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f35cddbe063b5645 : q11EdgeS005G010082P04AtanH4 = N3.frac (829267844395232120341415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanH4_exact : hsum (-q11EdgeS005G010082P04AtanDown ^ 2) 4 2 = q11EdgeS005G010082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge8 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (-207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P04AtanH4 = N3.frac (829267844395232120341415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f35cddbe063b5645
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-207628509980604141009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-207628509980604141009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH5) = N3.frac (-207628509980604141009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-207628509980604141009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829267844395232120341415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH5)) = N3.frac (829267844395232120341415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829267844395232120341415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829267844395232120341415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH5)) = q11EdgeS005G010082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P04AtanDown ^ 2) 4 1 q11EdgeS005G010082P04AtanH5 q11EdgeS005G010082P04AtanH4 q11EdgeS005G010082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4cf8c0621fd66537 : q11EdgeS005G010082P04AtanH3 = N3.frac (62664980975912649573395162916773390689376616551) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanH3_exact : hsum (-q11EdgeS005G010082P04AtanDown ^ 2) 3 3 = q11EdgeS005G010082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge8 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (-207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P04AtanH3 = N3.frac (62664980975912649573395162916773390689376616551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4cf8c0621fd66537
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P04AtanH4 = N3.frac (829267844395232120341415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f35cddbe063b5645
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-207628509980604141009 : Int) * (829267844395232120341415 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-19131071878512170452774248429199330209176415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH4) = N3.frac (-19131071878512170452774248429199330209176415) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-19131071878512170452774248429199330209176415 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62664980975912649573395162916773390689376616551 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH4)) = N3.frac (62664980975912649573395162916773390689376616551) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62664980975912649573395162916773390689376616551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62664980975912649573395162916773390689376616551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH4)) = q11EdgeS005G010082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P04AtanDown ^ 2) 3 2 q11EdgeS005G010082P04AtanH4 q11EdgeS005G010082P04AtanH3 q11EdgeS005G010082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2bf9fb106d7393a4 : q11EdgeS005G010082P04AtanH2 = N3.frac (4735657015827089998013970602459056324109117467817988351050175312976331) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanH2_exact : hsum (-q11EdgeS005G010082P04AtanDown ^ 2) 2 4 = q11EdgeS005G010082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge8 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (-207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P04AtanH2 = N3.frac (4735657015827089998013970602459056324109117467817988351050175312976331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2bf9fb106d7393a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P04AtanH3 = N3.frac (62664980975912649573395162916773390689376616551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4cf8c0621fd66537
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-207628509980604141009 : Int) * (62664980975912649573395162916773390689376616551 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-1858719518284521169484810571279734890203990109830481124812018177137 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH3) = N3.frac (-1858719518284521169484810571279734890203990109830481124812018177137) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-1858719518284521169484810571279734890203990109830481124812018177137 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4735657015827089998013970602459056324109117467817988351050175312976331 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH3)) = N3.frac (4735657015827089998013970602459056324109117467817988351050175312976331) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4735657015827089998013970602459056324109117467817988351050175312976331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4735657015827089998013970602459056324109117467817988351050175312976331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH3)) = q11EdgeS005G010082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P04AtanDown ^ 2) 2 3 q11EdgeS005G010082P04AtanH3 q11EdgeS005G010082P04AtanH2 q11EdgeS005G010082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f6139cd003e1d9d6 : q11EdgeS005G010082P04AtanH1 = N3.frac (1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanH1_exact : hsum (-q11EdgeS005G010082P04AtanDown ^ 2) 1 5 = q11EdgeS005G010082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge8 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (-207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P04AtanH1 = N3.frac (1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f6139cd003e1d9d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P04AtanH2 = N3.frac (4735657015827089998013970602459056324109117467817988351050175312976331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2bf9fb106d7393a4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-207628509980604141009 : Int) * (4735657015827089998013970602459056324109117467817988351050175312976331 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-983257409975372978214821582533030756727537962944674636422652152961809463660491791403457979 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH2) = N3.frac (-983257409975372978214821582533030756727537962944674636422652152961809463660491791403457979) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-983257409975372978214821582533030756727537962944674636422652152961809463660491791403457979 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH2)) = N3.frac (1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH2)) = q11EdgeS005G010082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P04AtanDown ^ 2) 1 4 q11EdgeS005G010082P04AtanH2 q11EdgeS005G010082P04AtanH1 q11EdgeS005G010082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_36e383b85a82575e : q11EdgeS005G010082P04AtanH0 = N3.frac (135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanH0_exact : hsum (-q11EdgeS005G010082P04AtanDown ^ 2) 0 6 = q11EdgeS005G010082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge8 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (-207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P04AtanH0 = N3.frac (135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_36e383b85a82575e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P04AtanH1 = N3.frac (1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f6139cd003e1d9d6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-207628509980604141009 : Int) * (1789641886944421636981587741052653689455109572537189876650535638972970115400754826067179316943 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-123860226128382358538228931394694683466271873188535481594216294823649747565682321664289187806110367935153958271829 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH1) = N3.frac (-123860226128382358538228931394694683466271873188535481594216294823649747565682321664289187806110367935153958271829) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-123860226128382358538228931394694683466271873188535481594216294823649747565682321664289187806110367935153958271829 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH1)) = N3.frac (135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P04AtanDown ^ 2)) * q11EdgeS005G010082P04AtanH1)) = q11EdgeS005G010082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P04AtanDown ^ 2) 0 5 q11EdgeS005G010082P04AtanH1 q11EdgeS005G010082P04AtanH0 q11EdgeS005G010082P04AtanH1_exact hBridge33
theorem q11EdgeS005G010082P04AtanP0_exact : (q11EdgeS005G010082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_481c6393a74b0283 : q11EdgeS005G010082P04AtanP1 = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanP1_exact : (q11EdgeS005G010082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P04AtanP1 = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_481c6393a74b0283
  have hBridge2 : q11EdgeS005G010082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge10 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (207628509980604141009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P04AtanP0 * (q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207628509980604141009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (207628509980604141009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P04AtanP0 * (q11EdgeS005G010082P04AtanDown ^ 2)) = q11EdgeS005G010082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04AtanDown ^ 2) 0 q11EdgeS005G010082P04AtanP0 q11EdgeS005G010082P04AtanP1 q11EdgeS005G010082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b74f5f1ede5cf07d : q11EdgeS005G010082P04AtanP2 = N3.frac (43109598156765833395433332525998755538081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanP2_exact : (q11EdgeS005G010082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P04AtanP2 = N3.frac (43109598156765833395433332525998755538081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b74f5f1ede5cf07d
  have hBridge2 : q11EdgeS005G010082P04AtanP1 = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_481c6393a74b0283
  have hBridge3 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge10 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207628509980604141009 : Int) * (207628509980604141009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (43109598156765833395433332525998755538081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P04AtanP1 * (q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (43109598156765833395433332525998755538081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43109598156765833395433332525998755538081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (43109598156765833395433332525998755538081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P04AtanP1 * (q11EdgeS005G010082P04AtanDown ^ 2)) = q11EdgeS005G010082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04AtanDown ^ 2) 1 q11EdgeS005G010082P04AtanP1 q11EdgeS005G010082P04AtanP2 q11EdgeS005G010082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ed14b31b0f62f3b6 : q11EdgeS005G010082P04AtanP3 = N3.frac (8950781631151888719794760019563234213210520585451900593263729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanP3_exact : (q11EdgeS005G010082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P04AtanP3 = N3.frac (8950781631151888719794760019563234213210520585451900593263729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ed14b31b0f62f3b6
  have hBridge2 : q11EdgeS005G010082P04AtanP2 = N3.frac (43109598156765833395433332525998755538081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b74f5f1ede5cf07d
  have hBridge3 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge10 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43109598156765833395433332525998755538081 : Int) * (207628509980604141009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (8950781631151888719794760019563234213210520585451900593263729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P04AtanP2 * (q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (8950781631151888719794760019563234213210520585451900593263729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8950781631151888719794760019563234213210520585451900593263729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (8950781631151888719794760019563234213210520585451900593263729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P04AtanP2 * (q11EdgeS005G010082P04AtanDown ^ 2)) = q11EdgeS005G010082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04AtanDown ^ 2) 2 q11EdgeS005G010082P04AtanP2 q11EdgeS005G010082P04AtanP3 q11EdgeS005G010082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a274f7235ebe513d : q11EdgeS005G010082P04AtanP4 = N3.frac (1858437453237828140199738522157022494669789813274367710174336259393897467841162561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanP4_exact : (q11EdgeS005G010082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P04AtanP4 = N3.frac (1858437453237828140199738522157022494669789813274367710174336259393897467841162561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a274f7235ebe513d
  have hBridge2 : q11EdgeS005G010082P04AtanP3 = N3.frac (8950781631151888719794760019563234213210520585451900593263729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ed14b31b0f62f3b6
  have hBridge3 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge10 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8950781631151888719794760019563234213210520585451900593263729 : Int) * (207628509980604141009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1858437453237828140199738522157022494669789813274367710174336259393897467841162561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P04AtanP3 * (q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (1858437453237828140199738522157022494669789813274367710174336259393897467841162561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1858437453237828140199738522157022494669789813274367710174336259393897467841162561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1858437453237828140199738522157022494669789813274367710174336259393897467841162561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P04AtanP3 * (q11EdgeS005G010082P04AtanDown ^ 2)) = q11EdgeS005G010082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04AtanDown ^ 2) 3 q11EdgeS005G010082P04AtanP3 q11EdgeS005G010082P04AtanP4 q11EdgeS005G010082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec59fe79bfd8ea32 : q11EdgeS005G010082P04AtanP5 = N3.frac (385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanP5_exact : (q11EdgeS005G010082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P04AtanP5 = N3.frac (385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ec59fe79bfd8ea32
  have hBridge2 : q11EdgeS005G010082P04AtanP4 = N3.frac (1858437453237828140199738522157022494669789813274367710174336259393897467841162561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a274f7235ebe513d
  have hBridge3 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge10 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1858437453237828140199738522157022494669789813274367710174336259393897467841162561 : Int) * (207628509980604141009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P04AtanP4 * (q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P04AtanP4 * (q11EdgeS005G010082P04AtanDown ^ 2)) = q11EdgeS005G010082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04AtanDown ^ 2) 4 q11EdgeS005G010082P04AtanP4 q11EdgeS005G010082P04AtanP5 q11EdgeS005G010082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_99b1cfb104865c92 : q11EdgeS005G010082P04AtanP6 = N3.frac (80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanP6_exact : (q11EdgeS005G010082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P04AtanP6 = N3.frac (80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_99b1cfb104865c92
  have hBridge2 : q11EdgeS005G010082P04AtanP5 = N3.frac (385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ec59fe79bfd8ea32
  have hBridge3 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14409320247 : Int) * (-14409320247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207628509980604141009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P04AtanDown ^ 2) = (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanDown) := pow_two q11EdgeS005G010082P04AtanDown
  have hBridge10 : (q11EdgeS005G010082P04AtanDown ^ 2) = N3.frac (207628509980604141009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385864599307918941599148740750658659653943063476304896529731421675703452226411064796054963781335564049 : Int) * (207628509980604141009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P04AtanP5 * (q11EdgeS005G010082P04AtanDown ^ 2)) = N3.frac (80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P04AtanP5 * (q11EdgeS005G010082P04AtanDown ^ 2)) = q11EdgeS005G010082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P04AtanDown ^ 2) 5 q11EdgeS005G010082P04AtanP5 q11EdgeS005G010082P04AtanP6 q11EdgeS005G010082P04AtanP5_exact hBridge19
def q11EdgeS005G010082P04AtanSeries : QI := ⟨((-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281 : Rat) / (715 * 2 ^ 494)), ((-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS005G010082P04AtanShifted : QI := ⟨((671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Rat) / (68187713623046875 * 2 ^ 494)), ((671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS005G010082P04AtanPositive : QI := ⟨((671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Rat) / (68187713623046875 * 2 ^ 494)), ((671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS005G010082P04AtanValue : QI := ⟨((105886157703 : Rat) / 549755813888), ((13235769713 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_9b155c62a8a56b94 : q11EdgeS005G010082P04AtanSeries.lo = N3.frac (-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9cfa36142f827a8f : q11EdgeS005G010082P04AtanSeries.hi = N3.frac (-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanSeries_exact : atser q11EdgeS005G010082P04AtanRatio = q11EdgeS005G010082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P04AtanRatio q11EdgeS005G010082P04AtanDown q11EdgeS005G010082P04AtanUp q11EdgeS005G010082P04AtanH0 q11EdgeS005G010082P04AtanP6 q11EdgeS005G010082P04AtanSeries
    q11EdgeS005G010082P04AtanDown_exact q11EdgeS005G010082P04AtanUp_exact q11EdgeS005G010082P04AtanH0_exact q11EdgeS005G010082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P04AtanDown = N3.frac (-14409320247) (274877906944) := by simp only [q11EdgeS005G010082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P04AtanUp = N3.frac (-57637280987) (1099511627776) := by simp only [q11EdgeS005G010082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P04AtanH0 = N3.frac (135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_36e383b85a82575e
  have hBridge7 : q11EdgeS005G010082P04AtanP6 = N3.frac (80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_99b1cfb104865c92
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-14409320247 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-14409320247 : Int) * (135320536073977639933670971412848977771495331869036437439478042282271018841955979155072251063360787147337629758407851 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (-1949876940285659896921520865415322971356060624966491090377419791769849880940714783521892539995151870107989480622815965898059197 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanH0) = N3.frac (-1949876940285659896921520865415322971356060624966491090377419791769849880940714783521892539995151870107989480622815965898059197) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G010082P04AtanDown) = N3.frac (14409320247) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14409320247) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14409320247 : Int) * (80116491808566065687213158329520486001310323041399665455843333739894495093702006941002971989236222722915040232052146985441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1154424187535780658343892531322376236739960906330550818671909833318239979797522490799528658771675370147101160076528579917135015523927 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G010082P04AtanDown) * q11EdgeS005G010082P04AtanP6) = N3.frac (1154424187535780658343892531322376236739960906330550818671909833318239979797522490799528658771675370147101160076528579917135015523927) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1154424187535780658343892531322376236739960906330550818671909833318239979797522490799528658771675370147101160076528579917135015523927 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1154424187535780658343892531322376236739960906330550818671909833318239979797522490799528658771675370147101160076528579917135015523927 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G010082P04AtanDown) * q11EdgeS005G010082P04AtanP6) / (13 : Rat)) = N3.frac (1154424187535780658343892531322376236739960906330550818671909833318239979797522490799528658771675370147101160076528579917135015523927) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-1949876940285659896921520865415322971356060624966491090377419791769849880940714783521892539995151870107989480622815965898059197 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1154424187535780658343892531322376236739960906330550818671909833318239979797522490799528658771675370147101160076528579917135015523927 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanH0) - (((-q11EdgeS005G010082P04AtanDown) * q11EdgeS005G010082P04AtanP6) / (13 : Rat))) = N3.frac (-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-1949876940285659896921520865415322971356060624966491090377419791769849880940714783521892539995151870107989480622815965898059197 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1154424187535780658343892531322376236739960906330550818671909833318239979797522490799528658771675370147101160076528579917135015523927 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-1915270969773286662291662899473942482459753919566168996212514637396710215611805080770730567512644114303815785823703360752632709292005429486332563903311 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanH0) + (((-q11EdgeS005G010082P04AtanDown) * q11EdgeS005G010082P04AtanP6) / (13 : Rat))) = N3.frac (-1915270969773286662291662899473942482459753919566168996212514637396710215611805080770730567512644114303815785823703360752632709292005429486332563903311) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-57637280987 : Int) * 274877906944 - (-14409320247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G010082P04AtanUp - q11EdgeS005G010082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-1915270969773286662291662899473942482459753919566168996212514637396710215611805080770730567512644114303815785823703360752632709292005429486332563903311 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanH0) + (((-q11EdgeS005G010082P04AtanDown) * q11EdgeS005G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P04AtanUp - q11EdgeS005G010082P04AtanDown)) = N3.frac (-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G010082P04AtanSeries.lo = N3.frac (-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b155c62a8a56b94
  have hBridge53 : q11EdgeS005G010082P04AtanSeries.hi = N3.frac (-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9cfa36142f827a8f
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanH0) - (((-q11EdgeS005G010082P04AtanDown) * q11EdgeS005G010082P04AtanP6) / (13 : Rat))) = q11EdgeS005G010082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G010082P04AtanDown * q11EdgeS005G010082P04AtanH0) + (((-q11EdgeS005G010082P04AtanDown) * q11EdgeS005G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P04AtanUp - q11EdgeS005G010082P04AtanDown)) = q11EdgeS005G010082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9f5da835c078f733 : q11EdgeS005G010082P04AtanShifted.lo = N3.frac (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01f33c5291221119 : q11EdgeS005G010082P04AtanShifted.hi = N3.frac (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanShifted_exact : atanS q11EdgeS005G010082P04AtanReduced = q11EdgeS005G010082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P04AtanReduced q11EdgeS005G010082P04AtanRatio q11EdgeS005G010082P04AtanIndex q11EdgeS005G010082P04AtanSeries q11EdgeS005G010082P04AtanShifted
    q11EdgeS005G010082P04AtanIndex_exact q11EdgeS005G010082P04AtanRatio_exact q11EdgeS005G010082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P04AtanSeries.lo = N3.frac (-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b155c62a8a56b94
  have hBridge9 : q11EdgeS005G010082P04AtanSeries.hi = N3.frac (-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9cfa36142f827a8f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (-1915270969773286789278323528409814900287932365027555037608214333757300269521886745777128345240118102251968250707994076933760317710149220371184271535281 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Int) * 1000000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G010082P04AtanSeries.lo) = N3.frac (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (-1915270969740026522267895928162405425010798832074146367547462962958229224097299026946661478541237611823153965063642867763929968989766886115807157244751 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Int) * 1000000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G010082P04AtanSeries.hi) = N3.frac (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082P04AtanShifted.lo = N3.frac (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f5da835c078f733
  have hBridge21 : q11EdgeS005G010082P04AtanShifted.hi = N3.frac (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01f33c5291221119
  have hInt22 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G010082P04AtanSeries.lo) = q11EdgeS005G010082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G010082P04AtanSeries.hi) = q11EdgeS005G010082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_77d8a2135df90b43 : q11EdgeS005G010082P04AtanPositive.lo = N3.frac (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_832794b685e9ae73 : q11EdgeS005G010082P04AtanPositive.hi = N3.frac (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P04AtanPositive_exact : atanP q11EdgeS005G010082P04AtanMagnitude = q11EdgeS005G010082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P04AtanMagnitude q11EdgeS005G010082P04AtanReduced q11EdgeS005G010082P04AtanShifted q11EdgeS005G010082P04AtanPositive
    q11EdgeS005G010082P04AtanReduced_exact q11EdgeS005G010082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P04AtanMagnitude = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2525354719746828457531 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P04AtanShifted.lo = N3.frac (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f5da835c078f733
  have hBridge10 : q11EdgeS005G010082P04AtanShifted.hi = N3.frac (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01f33c5291221119
  have hBridge11 : q11EdgeS005G010082P04AtanPositive.lo = N3.frac (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77d8a2135df90b43
  have hBridge12 : q11EdgeS005G010082P04AtanPositive.hi = N3.frac (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_832794b685e9ae73
  have hInt13 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P04AtanShifted.lo = q11EdgeS005G010082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P04AtanShifted.hi = q11EdgeS005G010082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P04AtanValue_exact : atanI q11EdgeS005G010082P04AtanArgument = q11EdgeS005G010082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P04AtanArgument q11EdgeS005G010082P04AtanMagnitude q11EdgeS005G010082P04AtanPositive q11EdgeS005G010082P04AtanValue
    q11EdgeS005G010082P04AtanMagnitude_exact q11EdgeS005G010082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P04AtanArgument = N3.frac (2525354719746828457531) (12948984616150000000000) := by simp only [q11EdgeS005G010082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12948984616150000000000 ≤ (2525354719746828457531 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P04AtanPositive.lo = N3.frac (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77d8a2135df90b43
  have hBridge10 : q11EdgeS005G010082P04AtanPositive.hi = N3.frac (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_832794b685e9ae73
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (211772315406 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) ≤ (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3160940927950104912358864344279108144243809937650219525133059397354587055461311398745868645370983898617910732692574038314119417539681619167482745157930101789197074432 rfl
  have hInt13 : (671727835044007155095940852651717818612677686945790410337986060518846590408861129568607537347170619445912805230411761263256104536739929308917686712197129492013055007 : Int) * 1099511627776 < ((211772315406 : Int)+1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326637530606042658637763810880444837959702049858302932467405018476882934001395504982285829145261037912208416919622423201888867789523262073138310842069898210802925567 rfl
  have hBridge14 : (rdn q11EdgeS005G010082P04AtanPositive.lo) = N3.frac (211772315406) 1099511627776 := root129_rdn_cert (211772315406 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((211772315408 : Int)-1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) < (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3160954251135836612992165524895454606029386896822137255612116046294243397845016041784313954773847899020381694365478573663143805715455258325973655167290149020677177343 rfl
  have hInt17 : (671727835047179101343381898569475701225405876437243613407490985914368305030844181854408934309555552680555535158405357357499199273683889936663249491287736825295078369 : Int) * 1099511627776 ≤ (211772315408 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326624207420310958004462630264098376174125090686385201988348369537226591617690861943840519742397037509737455246717887852864479613749622914647400832709850979322822656 rfl
  have hBridge18 : (rup q11EdgeS005G010082P04AtanPositive.hi) = N3.frac (211772315408) 1099511627776 := root129_rup_cert (211772315408 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082P04AtanValue.lo = N3.frac (105886157703) (549755813888) := by simp only [q11EdgeS005G010082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082P04AtanValue.hi = N3.frac (13235769713) (68719476736) := by simp only [q11EdgeS005G010082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (211772315406 : Int) * 549755813888 = (105886157703 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082P04AtanPositive.lo) = q11EdgeS005G010082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (211772315408 : Int) * 68719476736 = (13235769713 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082P04AtanPositive.hi) = q11EdgeS005G010082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082P04 : EV := ⟨⟨((8170697853 : Rat) / 274877906944), ((32682791767 : Rat) / 1099511627776)⟩, ⟨((161100527549 : Rat) / 1099511627776), ((322201058269 : Rat) / 2199023255552)⟩, ⟨((105886157703 : Rat) / 549755813888), ((13235769713 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G010082P04AtU_exact : edge q11EdgeS005G010082P04U q11EdgeS005G010082Y = q11EdgeS005G010082P04 := by
  refine q11Edge082_exact q11EdgeS005G010082P04U q11EdgeS005G010082Y q11EdgeS005G010082P04LogArgument q11EdgeS005G010082P04AtanArgument q11EdgeS005G010082P04LogValue q11EdgeS005G010082P04AtanValue q11EdgeS005G010082P04
    q11EdgeS005G010082P04LogArgument_exact q11EdgeS005G010082P04AtanArgument_exact q11EdgeS005G010082P04LogValue_exact q11EdgeS005G010082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P04U = N3.frac (2525354719746828457531) (11394851455513409845000) := by simp only [q11EdgeS005G010082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (2525354719746828457531 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P04LogValue.lo = N3.frac (161100527549) (549755813888) := by simp only [q11EdgeS005G010082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P04LogValue.hi = N3.frac (322201058269) (1099511627776) := by simp only [q11EdgeS005G010082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (161100527549 : Int) * (1099511627776 : Int) = (161100527549 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.lo) = N3.frac (161100527549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (322201058269 : Int) * (2199023255552 : Int) = (322201058269 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.hi) = N3.frac (322201058269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P04AtanValue.lo = N3.frac (105886157703) (549755813888) := by simp only [q11EdgeS005G010082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P04AtanValue.hi = N3.frac (13235769713) (68719476736) := by simp only [q11EdgeS005G010082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((161100527549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-938411100227 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.lo) - (1 : Rat)) = N3.frac (-938411100227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (12528771672117272108472173854720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2525354719746828457531 : Int) * (-938411100227 : Int) * (12528771672117272108472173854720000 : Int) = (-2369820901021068535725499053959537 : Int) * 11394851455513409845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2369820901021068535725499053959537) (12528771672117272108472173854720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (105886157703 : Int) * (9788102868841618834743885824 : Int) = (2142372229936530969849140625 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P04AtanValue.lo) = N3.frac (2142372229936530969849140625) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12528771672117272108472173854720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (12528771672117272108472173854720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2369820901021068535725499053959537 : Int) * 9788102868841618834743885824 + (2142372229936530969849140625 : Int) * 12528771672117272108472173854720000) * (12528771672117272108472173854720000 : Int) = (372415553297691105681400946040463 : Int) * 12528771672117272108472173854720000 * 9788102868841618834743885824 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P04AtanValue.lo)) = N3.frac (372415553297691105681400946040463) (12528771672117272108472173854720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((322201058269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1876822197283 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1876822197283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2525354719746828457531 : Int) * (-1876822197283 : Int) * (25057543344234544216944347709440000 : Int) = (-4739641794034237255133805069088273 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4739641794034237255133805069088273) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1223512858605202354342985728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (13235769713 : Int) * (1223512858605202354342985728 : Int) = (267796528744595469788984375 : Int) * 2278970291102681969 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P04AtanValue.hi) = N3.frac (267796528744595469788984375) (1223512858605202354342985728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1223512858605202354342985728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4739641794034237255133805069088273 : Int) * 1223512858605202354342985728 + (267796528744595469788984375 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (744831114655077966144594930911727 : Int) * 25057543344234544216944347709440000 * 1223512858605202354342985728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P04AtanValue.hi)) = N3.frac (744831114655077966144594930911727) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12528771672117272108472173854720000 : Nat) := by decide +kernel
  have hInt79 : (32682791412 : Int) * 12528771672117272108472173854720000 ≤ (372415553297691105681400946040463 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (372415553297691105681400946040463 : Int) * 1099511627776 < ((32682791412 : Int)+1) * 12528771672117272108472173854720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P04AtanValue.lo))) = N3.frac (32682791412) 1099511627776 := root129_rdn_cert (32682791412 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt83 : ((32682791767 : Int)-1) * 25057543344234544216944347709440000 < (744831114655077966144594930911727 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (744831114655077966144594930911727 : Int) * 1099511627776 ≤ (32682791767 : Int) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P04AtanValue.hi))) = N3.frac (32682791767) 1099511627776 := root129_rup_cert (32682791767 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P04.g.lo = N3.frac (8170697853) (274877906944) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (32682791412 : Int) * 274877906944 = (8170697853 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P04AtanValue.lo))) = q11EdgeS005G010082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P04.g.hi = N3.frac (32682791767) (1099511627776) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (32682791767 : Int) * 1099511627776 = (32682791767 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P04AtanValue.hi))) = q11EdgeS005G010082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P04.l.lo = N3.frac (161100527549) (1099511627776) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (161100527549 : Int) * 1099511627776 = (161100527549 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.lo) = q11EdgeS005G010082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P04.l.hi = N3.frac (322201058269) (2199023255552) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (322201058269 : Int) * 2199023255552 = (322201058269 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P04LogValue.hi) = q11EdgeS005G010082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P04.a.lo = N3.frac (105886157703) (549755813888) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (105886157703 : Int) * 549755813888 = (105886157703 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P04AtanValue.lo = q11EdgeS005G010082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P04.a.hi = N3.frac (13235769713) (68719476736) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (13235769713 : Int) * 68719476736 = (13235769713 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P04AtanValue.hi = q11EdgeS005G010082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P04_exact : edge (q11EdgeS005G010082X - pinnedEdge 4) q11EdgeS005G010082Y = q11EdgeS005G010082P04 := by
  rw [q11EdgeS005G010082P04U_exact]
  exact q11EdgeS005G010082P04AtU_exact

end Li2Lean.P0.Q11Data
end
