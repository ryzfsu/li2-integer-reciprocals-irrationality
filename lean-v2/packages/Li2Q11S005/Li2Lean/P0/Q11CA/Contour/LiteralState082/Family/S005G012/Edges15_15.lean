/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G012.Coordinates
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

def q11EdgeS005G012082E2U : Rat := ((-921996209889373080439 : Rat) / 800359831592118445000)
def q11EdgeS005G012082E2LogArgument : Rat := ((1649572555691690254338960837711555964432721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082E2AtanArgument : Rat := ((-921996209889373080439 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082E2U_exact : q11EdgeS005G012082X - 2 = q11EdgeS005G012082E2U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 1 - (2 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (-921996209889373080439 : Int) * 800359831592118445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - (2 : Rat)) = N3.frac (-921996209889373080439) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082E2U = N3.frac (-921996209889373080439) (800359831592118445000) := by simp only [q11EdgeS005G012082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-921996209889373080439 : Int) * 800359831592118445000 = (-921996209889373080439 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - (2 : Rat)) = q11EdgeS005G012082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082E2LogArgument_exact : q11EdgeS005G012082E2U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082E2LogArgument := by
  have hBridge1 : q11EdgeS005G012082E2U = N3.frac (-921996209889373080439) (800359831592118445000) := by simp only [q11EdgeS005G012082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-921996209889373080439 : Int) * (-921996209889373080439 : Int) * (640575860026164198494969842909218025000000 : Int) = (850077011050368898893804587711555964432721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E2U * q11EdgeS005G012082E2U) = N3.frac (850077011050368898893804587711555964432721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2U ^ 2) = (q11EdgeS005G012082E2U * q11EdgeS005G012082E2U) := pow_two q11EdgeS005G012082E2U
  have hBridge8 : (q11EdgeS005G012082E2U ^ 2) = N3.frac (850077011050368898893804587711555964432721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178829029482500000 : Int) * (178829029482500000 : Int) * (25623034401046567939798793716368721 : Int) = (31979821785652854217806250000000000 : Int) * 160071966318423689 * 160071966318423689 := by decide +kernel
  have hBridge14 : (q11EdgeS005G012082Y * q11EdgeS005G012082Y) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G012082Y ^ 2) = (q11EdgeS005G012082Y * q11EdgeS005G012082Y) := pow_two q11EdgeS005G012082Y
  have hBridge16 : (q11EdgeS005G012082Y ^ 2) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := hBridge15.trans hBridge14
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((850077011050368898893804587711555964432721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (1649572555691690254338960837711555964432721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082E2U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (1649572555691690254338960837711555964432721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082E2LogArgument = N3.frac (1649572555691690254338960837711555964432721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1649572555691690254338960837711555964432721 : Int) * 640575860026164198494969842909218025000000 = (1649572555691690254338960837711555964432721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082E2U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082E2AtanArgument_exact : q11EdgeS005G012082E2U / q11EdgeS005G012082Y = q11EdgeS005G012082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G012082E2U = N3.frac (-921996209889373080439) (800359831592118445000) := by simp only [q11EdgeS005G012082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-921996209889373080439 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (-921996209889373080439 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E2U / q11EdgeS005G012082Y) = N3.frac (-921996209889373080439) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082E2AtanArgument = N3.frac (-921996209889373080439) (894145147412500000000) := by simp only [q11EdgeS005G012082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-921996209889373080439 : Int) * 894145147412500000000 = (-921996209889373080439 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082E2U / q11EdgeS005G012082Y) = q11EdgeS005G012082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082E2LogK : Int := 1
def q11EdgeS005G012082E2LogDown : Rat := ((1415698217045 : Rat) / 1099511627776)
def q11EdgeS005G012082E2LogUp : Rat := ((707849108523 : Rat) / 549755813888)
def q11EdgeS005G012082E2LogY : Rat := ((316186589269 : Rat) / 2515209844821)
theorem q11EdgeS005G012082E2LogK_exact : logRed q11EdgeS005G012082E2LogArgument = q11EdgeS005G012082E2LogK := by
  have hBridge1 : q11EdgeS005G012082E2LogArgument = N3.frac (1649572555691690254338960837711555964432721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-59077070592912289276784432823664999122319 : Int) * 1649572555691690254338960837711555964432721 + (152131730840978489408124055311694219974549 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082E2LogArgument.num = (1649572555691690254338960837711555964432721 : Int) ∧ q11EdgeS005G012082E2LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (-59077070592912289276784432823664999122319) (152131730840978489408124055311694219974549) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1649572555691690254338960837711555964432721 := by decide +kernel
  have hInt6 : (1649572555691690254338960837711555964432721 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1649572555691690254338960837711555964432721 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 640575860026164198494969842909218025000000 := by decide +kernel
  have hInt9 : (640575860026164198494969842909218025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 640575860026164198494969842909218025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2562303440104656793979879371636872100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1649572555691690254338960837711555964432721 : Int) * 1 * (2562303440104656793979879371636872100000000 : Int) = (1649572555691690254338960837711555964432721 : Int) * 640575860026164198494969842909218025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082E2LogArgument / pow2z (2 : Int)) = N3.frac (1649572555691690254338960837711555964432721) (2562303440104656793979879371636872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2562303440104656793979879371636872100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1649572555691690254338960837711555964432721 : Int) * 3 ≤ (4 : Int) * 2562303440104656793979879371636872100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2562303440104656793979879371636872100000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1649572555691690254338960837711555964432721 : Int) * 3 < (2 : Int) * 2562303440104656793979879371636872100000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G012082E2LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1649572555691690254338960837711555964432721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G012082E2LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS005G012082E2LogDown_exact : rdn (q11EdgeS005G012082E2LogArgument / pow2z q11EdgeS005G012082E2LogK) = q11EdgeS005G012082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G012082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogArgument = N3.frac (1649572555691690254338960837711555964432721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1649572555691690254338960837711555964432721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (1649572555691690254338960837711555964432721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E2LogArgument / pow2z q11EdgeS005G012082E2LogK) = N3.frac (1649572555691690254338960837711555964432721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : (1415698217045 : Int) * 1281151720052328396989939685818436050000000 ≤ (1649572555691690254338960837711555964432721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1649572555691690254338960837711555964432721 : Int) * 1099511627776 < ((1415698217045 : Int)+1) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082E2LogArgument / pow2z q11EdgeS005G012082E2LogK)) = N3.frac (1415698217045) 1099511627776 := root129_rdn_cert (1415698217045 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082E2LogDown = N3.frac (1415698217045) (1099511627776) := by simp only [q11EdgeS005G012082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1415698217045 : Int) * 1099511627776 = (1415698217045 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082E2LogArgument / pow2z q11EdgeS005G012082E2LogK)) = q11EdgeS005G012082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082E2LogUp_exact : rup (q11EdgeS005G012082E2LogArgument / pow2z q11EdgeS005G012082E2LogK) = q11EdgeS005G012082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G012082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogArgument = N3.frac (1649572555691690254338960837711555964432721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1649572555691690254338960837711555964432721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (1649572555691690254338960837711555964432721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E2LogArgument / pow2z q11EdgeS005G012082E2LogK) = N3.frac (1649572555691690254338960837711555964432721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : ((1415698217046 : Int)-1) * 1281151720052328396989939685818436050000000 < (1649572555691690254338960837711555964432721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1649572555691690254338960837711555964432721 : Int) * 1099511627776 ≤ (1415698217046 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082E2LogArgument / pow2z q11EdgeS005G012082E2LogK)) = N3.frac (1415698217046) 1099511627776 := root129_rup_cert (1415698217046 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082E2LogUp = N3.frac (707849108523) (549755813888) := by simp only [q11EdgeS005G012082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1415698217046 : Int) * 549755813888 = (707849108523 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082E2LogArgument / pow2z q11EdgeS005G012082E2LogK)) = q11EdgeS005G012082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082E2LogY_exact : logCoordinate q11EdgeS005G012082E2LogDown = q11EdgeS005G012082E2LogY := by
  have hBridge1 : q11EdgeS005G012082E2LogDown = N3.frac (1415698217045) (1099511627776) := by simp only [q11EdgeS005G012082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1415698217045 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (316186589269 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082E2LogDown - (1 : Rat)) = N3.frac (316186589269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1415698217045 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2515209844821 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082E2LogDown + (1 : Rat)) = N3.frac (2515209844821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (316186589269 : Int) * 1099511627776 * (2515209844821 : Int) = (316186589269 : Int) * 1099511627776 * (2515209844821 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082E2LogDown - (1 : Rat)) / (q11EdgeS005G012082E2LogDown + (1 : Rat))) = N3.frac (316186589269) (2515209844821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082E2LogDown = ((q11EdgeS005G012082E2LogDown - (1 : Rat)) / (q11EdgeS005G012082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082E2LogDown = N3.frac (316186589269) (2515209844821) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (316186589269 : Int) * 2515209844821 = (316186589269 : Int) * 2515209844821 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082E2LogDown = q11EdgeS005G012082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082E2LogH0 : Rat := ((1307330067165751494788748151327294894427243309562349591892482378753046180163158809973634000188362117520751247320395418733457764 : Rat) / 1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795)
def q11EdgeS005G012082E2LogH1 : Rat := ((69176265573301015652328634445755586659245985969013669305788433531834735848595806886383510487855305529 : Rat) / 205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995)
def q11EdgeS005G012082E2LogH2 : Rat := ((6572792836220962779485624763464650501110282258207103112109240218795017640224 : Rat) / 32492626637081384926978670740066730430780833148588418312885781520887612748195)
def q11EdgeS005G012082E2LogH3 : Rat := ((148573707341486722091347495329865255173972299169197 : Rat) / 1027226861376651727390242666274283100277986388012479)
def q11EdgeS005G012082E2LogH4 : Rat := ((2610698215978938431827100 : Rat) / 23196362066109755968580817)
def q11EdgeS005G012082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082E2LogP1 : Rat := ((99973959233563305954361 : Rat) / 6326280563484478900522041)
def q11EdgeS005G012082E2LogP2 : Rat := ((9994792524834177801323302858728444557014918321 : Rat) / 40021825767921495872347116867829211699142326805681)
def q11EdgeS005G012082E2LogP3 : Rat := ((999218980425695357736411358771075058126054854416605172235125368747881 : Rat) / 253189298470764038392041590182338159200889608950039623217291804058864514921)
def q11EdgeS005G012082E2LogP4 : Rat := ((99895877614481158681401662043034351345809134594307096365298349798276383424464280150301459041 : Rat) / 1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761)
def q11EdgeS005G012082E2LogP5 : Rat := ((9986986396231168591137408761513639776642844161667425245207337358090626111359685368608694591510573707459941256827801 : Rat) / 10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201)
def q11EdgeS005G012082E2LogP6 : Rat := ((998438570842966162477440671141626588252431931721011800975562839621067321188337431787379704850930492495675077961580716309891015249741990161 : Rat) / 64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241)
theorem q11EdgeS005G012082E2LogH6_exact : hsum (q11EdgeS005G012082E2LogY ^ 2) 6 0 = q11EdgeS005G012082E2LogH6 := by
  have hBridge1 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge8 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082E2LogH5_exact : hsum (q11EdgeS005G012082E2LogY ^ 2) 5 1 = q11EdgeS005G012082E2LogH5 := by
  have hBridge1 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge8 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99973959233563305954361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6326280563484478900522041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH6)) = q11EdgeS005G012082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 5 0 q11EdgeS005G012082E2LogH6 q11EdgeS005G012082E2LogH5 q11EdgeS005G012082E2LogH6_exact hBridge32
theorem q11EdgeS005G012082E2LogH4_exact : hsum (q11EdgeS005G012082E2LogY ^ 2) 4 2 = q11EdgeS005G012082E2LogH4 := by
  have hBridge1 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge8 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogH4 = N3.frac (2610698215978938431827100) (23196362066109755968580817) := by simp only [q11EdgeS005G012082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69589086198329267905742451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99973959233563305954361 : Int) * (1 : Int) * (69589086198329267905742451 : Int) = (99973959233563305954361 : Int) * 6326280563484478900522041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH5) = N3.frac (99973959233563305954361) (69589086198329267905742451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69589086198329267905742451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23196362066109755968580817 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69589086198329267905742451 + (99973959233563305954361 : Int) * 9) * (23196362066109755968580817 : Int) = (2610698215978938431827100 : Int) * 9 * 69589086198329267905742451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH5)) = N3.frac (2610698215978938431827100) (23196362066109755968580817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23196362066109755968580817 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23196362066109755968580817 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2610698215978938431827100 : Int) * 23196362066109755968580817 = (2610698215978938431827100 : Int) * 23196362066109755968580817 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH5)) = q11EdgeS005G012082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 4 1 q11EdgeS005G012082E2LogH5 q11EdgeS005G012082E2LogH4 q11EdgeS005G012082E2LogH5_exact hBridge32
theorem q11EdgeS005G012082E2LogH3_exact : hsum (q11EdgeS005G012082E2LogY ^ 2) 3 3 = q11EdgeS005G012082E2LogH3 := by
  have hBridge1 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge8 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogH3 = N3.frac (148573707341486722091347495329865255173972299169197) (1027226861376651727390242666274283100277986388012479) := by simp only [q11EdgeS005G012082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E2LogH4 = N3.frac (2610698215978938431827100) (23196362066109755968580817) := by simp only [q11EdgeS005G012082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23196362066109755968580817 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (146746694482378818198606095182040442896855198287497 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99973959233563305954361 : Int) * (2610698215978938431827100 : Int) * (146746694482378818198606095182040442896855198287497 : Int) = (261001837015414841820200021117830325302442983100 : Int) * 6326280563484478900522041 * 23196362066109755968580817 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH4) = N3.frac (261001837015414841820200021117830325302442983100) (146746694482378818198606095182040442896855198287497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (146746694482378818198606095182040442896855198287497 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1027226861376651727390242666274283100277986388012479 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 146746694482378818198606095182040442896855198287497 + (261001837015414841820200021117830325302442983100 : Int) * 7) * (1027226861376651727390242666274283100277986388012479 : Int) = (148573707341486722091347495329865255173972299169197 : Int) * 7 * 146746694482378818198606095182040442896855198287497 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH4)) = N3.frac (148573707341486722091347495329865255173972299169197) (1027226861376651727390242666274283100277986388012479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1027226861376651727390242666274283100277986388012479 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1027226861376651727390242666274283100277986388012479 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (148573707341486722091347495329865255173972299169197 : Int) * 1027226861376651727390242666274283100277986388012479 = (148573707341486722091347495329865255173972299169197 : Int) * 1027226861376651727390242666274283100277986388012479 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH4)) = q11EdgeS005G012082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 3 2 q11EdgeS005G012082E2LogH4 q11EdgeS005G012082E2LogH3 q11EdgeS005G012082E2LogH4_exact hBridge32
theorem q11EdgeS005G012082E2LogH2_exact : hsum (q11EdgeS005G012082E2LogY ^ 2) 2 4 = q11EdgeS005G012082E2LogH2 := by
  have hBridge1 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge8 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogH2 = N3.frac (6572792836220962779485624763464650501110282258207103112109240218795017640224) (32492626637081384926978670740066730430780833148588418312885781520887612748195) := by simp only [q11EdgeS005G012082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E2LogH3 = N3.frac (148573707341486722091347495329865255173972299169197) (1027226861376651727390242666274283100277986388012479) := by simp only [q11EdgeS005G012082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1027226861376651727390242666274283100277986388012479 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6498525327416276985395734148013346086156166629717683662577156304177522549639 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99973959233563305954361 : Int) * (148573707341486722091347495329865255173972299169197 : Int) * (6498525327416276985395734148013346086156166629717683662577156304177522549639 : Int) = (14853501760937158817978123090260882990823125697883889906416782923499018117 : Int) * 6326280563484478900522041 * 1027226861376651727390242666274283100277986388012479 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH3) = N3.frac (14853501760937158817978123090260882990823125697883889906416782923499018117) (6498525327416276985395734148013346086156166629717683662577156304177522549639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6498525327416276985395734148013346086156166629717683662577156304177522549639 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32492626637081384926978670740066730430780833148588418312885781520887612748195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6498525327416276985395734148013346086156166629717683662577156304177522549639 + (14853501760937158817978123090260882990823125697883889906416782923499018117 : Int) * 5) * (32492626637081384926978670740066730430780833148588418312885781520887612748195 : Int) = (6572792836220962779485624763464650501110282258207103112109240218795017640224 : Int) * 5 * 6498525327416276985395734148013346086156166629717683662577156304177522549639 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH3)) = N3.frac (6572792836220962779485624763464650501110282258207103112109240218795017640224) (32492626637081384926978670740066730430780833148588418312885781520887612748195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32492626637081384926978670740066730430780833148588418312885781520887612748195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32492626637081384926978670740066730430780833148588418312885781520887612748195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6572792836220962779485624763464650501110282258207103112109240218795017640224 : Int) * 32492626637081384926978670740066730430780833148588418312885781520887612748195 = (6572792836220962779485624763464650501110282258207103112109240218795017640224 : Int) * 32492626637081384926978670740066730430780833148588418312885781520887612748195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH3)) = q11EdgeS005G012082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 2 3 q11EdgeS005G012082E2LogH3 q11EdgeS005G012082E2LogH2 q11EdgeS005G012082E2LogH3_exact hBridge32
theorem q11EdgeS005G012082E2LogH1_exact : hsum (q11EdgeS005G012082E2LogY ^ 2) 1 5 = q11EdgeS005G012082E2LogH1 := by
  have hBridge1 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge8 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogH1 = N3.frac (69176265573301015652328634445755586659245985969013669305788433531834735848595806886383510487855305529) (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995) := by simp only [q11EdgeS005G012082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E2LogH2 = N3.frac (6572792836220962779485624763464650501110282258207103112109240218795017640224) (32492626637081384926978670740066730430780833148588418312885781520887612748195) := by simp only [q11EdgeS005G012082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32492626637081384926978670740066730430780833148588418312885781520887612748195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99973959233563305954361 : Int) * (6572792836220962779485624763464650501110282258207103112109240218795017640224 : Int) * (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 : Int) = (657108123059011472037730812219322646084656169554535350638606048719772922684404968849450210461816864 : Int) * 6326280563484478900522041 * 32492626637081384926978670740066730430780833148588418312885781520887612748195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH2) = N3.frac (657108123059011472037730812219322646084656169554535350638606048719772922684404968849450210461816864) (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 + (657108123059011472037730812219322646084656169554535350638606048719772922684404968849450210461816864 : Int) * 3) * (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 : Int) = (69176265573301015652328634445755586659245985969013669305788433531834735848595806886383510487855305529 : Int) * 3 * 205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH2)) = N3.frac (69176265573301015652328634445755586659245985969013669305788433531834735848595806886383510487855305529) (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69176265573301015652328634445755586659245985969013669305788433531834735848595806886383510487855305529 : Int) * 205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 = (69176265573301015652328634445755586659245985969013669305788433531834735848595806886383510487855305529 : Int) * 205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH2)) = q11EdgeS005G012082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 1 4 q11EdgeS005G012082E2LogH2 q11EdgeS005G012082E2LogH1 q11EdgeS005G012082E2LogH2_exact hBridge32
theorem q11EdgeS005G012082E2LogH0_exact : hsum (q11EdgeS005G012082E2LogY ^ 2) 0 6 = q11EdgeS005G012082E2LogH0 := by
  have hBridge1 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge8 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E2LogH0 = N3.frac (1307330067165751494788748151327294894427243309562349591892482378753046180163158809973634000188362117520751247320395418733457764) (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795) := by simp only [q11EdgeS005G012082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E2LogH1 = N3.frac (69176265573301015652328634445755586659245985969013669305788433531834735848595806886383510487855305529) (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995) := by simp only [q11EdgeS005G012082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99973959233563305954361 : Int) * (69176265573301015652328634445755586659245985969013669305788433531834735848595806886383510487855305529 : Int) * (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 : Int) = (6915825154355344514361296119021694150951931112813896576227569925196727695313046237706569340516151375830220284838090584961969 : Int) * 6326280563484478900522041 * 205557472350726012540872710900608792039483989398377401865449482449344888777734205752602180832180465995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH1) = N3.frac (6915825154355344514361296119021694150951931112813896576227569925196727695313046237706569340516151375830220284838090584961969) (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 + (6915825154355344514361296119021694150951931112813896576227569925196727695313046237706569340516151375830220284838090584961969 : Int) * 1) * (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 : Int) = (1307330067165751494788748151327294894427243309562349591892482378753046180163158809973634000188362117520751247320395418733457764 : Int) * 1 * 1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH1)) = N3.frac (1307330067165751494788748151327294894427243309562349591892482378753046180163158809973634000188362117520751247320395418733457764) (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1307330067165751494788748151327294894427243309562349591892482378753046180163158809973634000188362117520751247320395418733457764 : Int) * 1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 = (1307330067165751494788748151327294894427243309562349591892482378753046180163158809973634000188362117520751247320395418733457764 : Int) * 1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082E2LogY ^ 2) * q11EdgeS005G012082E2LogH1)) = q11EdgeS005G012082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 0 5 q11EdgeS005G012082E2LogH1 q11EdgeS005G012082E2LogH0 q11EdgeS005G012082E2LogH1_exact hBridge32
theorem q11EdgeS005G012082E2LogP0_exact : (q11EdgeS005G012082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082E2LogP0 := by
  have hBridge1 : q11EdgeS005G012082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082E2LogP1_exact : (q11EdgeS005G012082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082E2LogP1 := by
  have hBridge1 : q11EdgeS005G012082E2LogP1 = N3.frac (99973959233563305954361) (6326280563484478900522041) := by simp only [q11EdgeS005G012082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge10 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (99973959233563305954361 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 1 * 6326280563484478900522041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E2LogP0 * (q11EdgeS005G012082E2LogY ^ 2)) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99973959233563305954361 : Int) * 6326280563484478900522041 = (99973959233563305954361 : Int) * 6326280563484478900522041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E2LogP0 * (q11EdgeS005G012082E2LogY ^ 2)) = q11EdgeS005G012082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 0 q11EdgeS005G012082E2LogP0 q11EdgeS005G012082E2LogP1 q11EdgeS005G012082E2LogP0_exact hBridge19
theorem q11EdgeS005G012082E2LogP2_exact : (q11EdgeS005G012082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082E2LogP2 := by
  have hBridge1 : q11EdgeS005G012082E2LogP2 = N3.frac (9994792524834177801323302858728444557014918321) (40021825767921495872347116867829211699142326805681) := by simp only [q11EdgeS005G012082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E2LogP1 = N3.frac (99973959233563305954361) (6326280563484478900522041) := by simp only [q11EdgeS005G012082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge10 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge9.trans hBridge8
  have hInt11 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40021825767921495872347116867829211699142326805681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99973959233563305954361 : Int) * (99973959233563305954361 : Int) * (40021825767921495872347116867829211699142326805681 : Int) = (9994792524834177801323302858728444557014918321 : Int) * 6326280563484478900522041 * 6326280563484478900522041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E2LogP1 * (q11EdgeS005G012082E2LogY ^ 2)) = N3.frac (9994792524834177801323302858728444557014918321) (40021825767921495872347116867829211699142326805681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40021825767921495872347116867829211699142326805681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40021825767921495872347116867829211699142326805681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9994792524834177801323302858728444557014918321 : Int) * 40021825767921495872347116867829211699142326805681 = (9994792524834177801323302858728444557014918321 : Int) * 40021825767921495872347116867829211699142326805681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E2LogP1 * (q11EdgeS005G012082E2LogY ^ 2)) = q11EdgeS005G012082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 1 q11EdgeS005G012082E2LogP1 q11EdgeS005G012082E2LogP2 q11EdgeS005G012082E2LogP1_exact hBridge19
theorem q11EdgeS005G012082E2LogP3_exact : (q11EdgeS005G012082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082E2LogP3 := by
  have hBridge1 : q11EdgeS005G012082E2LogP3 = N3.frac (999218980425695357736411358771075058126054854416605172235125368747881) (253189298470764038392041590182338159200889608950039623217291804058864514921) := by simp only [q11EdgeS005G012082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E2LogP2 = N3.frac (9994792524834177801323302858728444557014918321) (40021825767921495872347116867829211699142326805681) := by simp only [q11EdgeS005G012082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge10 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge9.trans hBridge8
  have hInt11 : (40021825767921495872347116867829211699142326805681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (253189298470764038392041590182338159200889608950039623217291804058864514921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9994792524834177801323302858728444557014918321 : Int) * (99973959233563305954361 : Int) * (253189298470764038392041590182338159200889608950039623217291804058864514921 : Int) = (999218980425695357736411358771075058126054854416605172235125368747881 : Int) * 40021825767921495872347116867829211699142326805681 * 6326280563484478900522041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E2LogP2 * (q11EdgeS005G012082E2LogY ^ 2)) = N3.frac (999218980425695357736411358771075058126054854416605172235125368747881) (253189298470764038392041590182338159200889608950039623217291804058864514921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253189298470764038392041590182338159200889608950039623217291804058864514921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (253189298470764038392041590182338159200889608950039623217291804058864514921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (999218980425695357736411358771075058126054854416605172235125368747881 : Int) * 253189298470764038392041590182338159200889608950039623217291804058864514921 = (999218980425695357736411358771075058126054854416605172235125368747881 : Int) * 253189298470764038392041590182338159200889608950039623217291804058864514921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E2LogP2 * (q11EdgeS005G012082E2LogY ^ 2)) = q11EdgeS005G012082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 2 q11EdgeS005G012082E2LogP2 q11EdgeS005G012082E2LogP3 q11EdgeS005G012082E2LogP2_exact hBridge19
theorem q11EdgeS005G012082E2LogP4_exact : (q11EdgeS005G012082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082E2LogP4 := by
  have hBridge1 : q11EdgeS005G012082E2LogP4 = N3.frac (99895877614481158681401662043034351345809134594307096365298349798276383424464280150301459041) (1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761) := by simp only [q11EdgeS005G012082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E2LogP3 = N3.frac (999218980425695357736411358771075058126054854416605172235125368747881) (253189298470764038392041590182338159200889608950039623217291804058864514921) := by simp only [q11EdgeS005G012082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge10 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge9.trans hBridge8
  have hInt11 : (253189298470764038392041590182338159200889608950039623217291804058864514921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (999218980425695357736411358771075058126054854416605172235125368747881 : Int) * (99973959233563305954361 : Int) * (1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761 : Int) = (99895877614481158681401662043034351345809134594307096365298349798276383424464280150301459041 : Int) * 253189298470764038392041590182338159200889608950039623217291804058864514921 * 6326280563484478900522041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E2LogP3 * (q11EdgeS005G012082E2LogY ^ 2)) = N3.frac (99895877614481158681401662043034351345809134594307096365298349798276383424464280150301459041) (1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99895877614481158681401662043034351345809134594307096365298349798276383424464280150301459041 : Int) * 1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761 = (99895877614481158681401662043034351345809134594307096365298349798276383424464280150301459041 : Int) * 1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E2LogP3 * (q11EdgeS005G012082E2LogY ^ 2)) = q11EdgeS005G012082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 3 q11EdgeS005G012082E2LogP3 q11EdgeS005G012082E2LogP4 q11EdgeS005G012082E2LogP3_exact hBridge19
theorem q11EdgeS005G012082E2LogP5_exact : (q11EdgeS005G012082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082E2LogP5 := by
  have hBridge1 : q11EdgeS005G012082E2LogP5 = N3.frac (9986986396231168591137408761513639776642844161667425245207337358090626111359685368608694591510573707459941256827801) (10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201) := by simp only [q11EdgeS005G012082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E2LogP4 = N3.frac (99895877614481158681401662043034351345809134594307096365298349798276383424464280150301459041) (1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761) := by simp only [q11EdgeS005G012082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge10 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge9.trans hBridge8
  have hInt11 : (1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99895877614481158681401662043034351345809134594307096365298349798276383424464280150301459041 : Int) * (99973959233563305954361 : Int) * (10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201 : Int) = (9986986396231168591137408761513639776642844161667425245207337358090626111359685368608694591510573707459941256827801 : Int) * 1601746537797865032786021123900847730177797319987356378172333629475414717748578226643653357133873761 * 6326280563484478900522041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E2LogP4 * (q11EdgeS005G012082E2LogY ^ 2)) = N3.frac (9986986396231168591137408761513639776642844161667425245207337358090626111359685368608694591510573707459941256827801) (10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9986986396231168591137408761513639776642844161667425245207337358090626111359685368608694591510573707459941256827801 : Int) * 10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201 = (9986986396231168591137408761513639776642844161667425245207337358090626111359685368608694591510573707459941256827801 : Int) * 10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E2LogP4 * (q11EdgeS005G012082E2LogY ^ 2)) = q11EdgeS005G012082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 4 q11EdgeS005G012082E2LogP4 q11EdgeS005G012082E2LogP5 q11EdgeS005G012082E2LogP4_exact hBridge19
theorem q11EdgeS005G012082E2LogP6_exact : (q11EdgeS005G012082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082E2LogP6 := by
  have hBridge1 : q11EdgeS005G012082E2LogP6 = N3.frac (998438570842966162477440671141626588252431931721011800975562839621067321188337431787379704850930492495675077961580716309891015249741990161) (64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241) := by simp only [q11EdgeS005G012082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E2LogP5 = N3.frac (9986986396231168591137408761513639776642844161667425245207337358090626111359685368608694591510573707459941256827801) (10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201) := by simp only [q11EdgeS005G012082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge10 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge9.trans hBridge8
  have hInt11 : (10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9986986396231168591137408761513639776642844161667425245207337358090626111359685368608694591510573707459941256827801 : Int) * (99973959233563305954361 : Int) * (64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241 : Int) = (998438570842966162477440671141626588252431931721011800975562839621067321188337431787379704850930492495675077961580716309891015249741990161 : Int) * 10133097989699190781358858612012518443711361390515862560905881627229995733515681275864369591022176359570813197679667492066201 * 6326280563484478900522041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E2LogP5 * (q11EdgeS005G012082E2LogY ^ 2)) = N3.frac (998438570842966162477440671141626588252431931721011800975562839621067321188337431787379704850930492495675077961580716309891015249741990161) (64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (998438570842966162477440671141626588252431931721011800975562839621067321188337431787379704850930492495675077961580716309891015249741990161 : Int) * 64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241 = (998438570842966162477440671141626588252431931721011800975562839621067321188337431787379704850930492495675077961580716309891015249741990161 : Int) * 64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E2LogP5 * (q11EdgeS005G012082E2LogY ^ 2)) = q11EdgeS005G012082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2LogY ^ 2) 5 q11EdgeS005G012082E2LogP5 q11EdgeS005G012082E2LogP6 q11EdgeS005G012082E2LogP5_exact hBridge19
def q11EdgeS005G012082E2LogPositive : QI := ⟨((520016181097 : Rat) / 549755813888), ((260008090551 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082E2LogPositive_exact : logPos q11EdgeS005G012082E2LogArgument q11EdgeS005G012082E2LogK = q11EdgeS005G012082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082E2LogArgument q11EdgeS005G012082E2LogK q11EdgeS005G012082E2LogDown q11EdgeS005G012082E2LogUp q11EdgeS005G012082E2LogY q11EdgeS005G012082E2LogH0 q11EdgeS005G012082E2LogP6 q11EdgeS005G012082E2LogPositive
    q11EdgeS005G012082E2LogDown_exact q11EdgeS005G012082E2LogUp_exact q11EdgeS005G012082E2LogY_exact q11EdgeS005G012082E2LogH0_exact q11EdgeS005G012082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E2LogDown = N3.frac (1415698217045) (1099511627776) := by simp only [q11EdgeS005G012082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082E2LogUp = N3.frac (707849108523) (549755813888) := by simp only [q11EdgeS005G012082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082E2LogY = N3.frac (316186589269) (2515209844821) := by simp only [q11EdgeS005G012082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082E2LogH0 = N3.frac (1307330067165751494788748151327294894427243309562349591892482378753046180163158809973634000188362117520751247320395418733457764) (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795) := by simp only [q11EdgeS005G012082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082E2LogP6 = N3.frac (998438570842966162477440671141626588252431931721011800975562839621067321188337431787379704850930492495675077961580716309891015249741990161) (64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241) := by simp only [q11EdgeS005G012082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1415698217045 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2515209844821 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2515209844821 ≤ (316186589269 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G012082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (316186589269 : Int) * (1307330067165751494788748151327294894427243309562349591892482378753046180163158809973634000188362117520751247320395418733457764 : Int) * (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 : Int) = (413360234985951650826492705646406447973107497324518850558298098299609504949838070054752234336891121486372883220813303109745078214027134516 : Int) * 2515209844821 * 1300414242011396150274386855208273200276291378449535695316254808827849452467845763735927430847845966144921027035557328148495795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0) = N3.frac (413360234985951650826492705646406447973107497324518850558298098299609504949838070054752234336891121486372883220813303109745078214027134516) (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (413360234985951650826492705646406447973107497324518850558298098299609504949838070054752234336891121486372883220813303109745078214027134516 : Int) * (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 : Int) = (826720469971903301652985411292812895946214994649037701116596196599219009899676140109504468673782242972745766441626606219490156428054269032 : Int) * 1 * 3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) = N3.frac (826720469971903301652985411292812895946214994649037701116596196599219009899676140109504468673782242972745766441626606219490156428054269032) (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (161237076527854485581706784331321464079301327956338147347959585661992126574028289701882727209387199947075447673708113387419344946915143864076985931477472929757861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (316186589269 : Int) * (998438570842966162477440671141626588252431931721011800975562839621067321188337431787379704850930492495675077961580716309891015249741990161 : Int) * (161237076527854485581706784331321464079301327956338147347959585661992126574028289701882727209387199947075447673708113387419344946915143864076985931477472929757861 : Int) = (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309 : Int) * 2515209844821 * 64104820860117637029870897853323389323424906777601773287091400948449089480961647841742946967933479703096319798542437174405398847003046084884631636241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) = N3.frac (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309) (161237076527854485581706784331321464079301327956338147347959585661992126574028289701882727209387199947075447673708113387419344946915143864076985931477472929757861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2515209844821 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (316186589269 : Int) * (316186589269 : Int) * (6326280563484478900522041 : Int) = (99973959233563305954361 : Int) * 2515209844821 * 2515209844821 := by decide +kernel
  have hBridge36 : (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) = N3.frac (99973959233563305954361) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G012082E2LogY ^ 2) = (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogY) := pow_two q11EdgeS005G012082E2LogY
  have hBridge38 : (q11EdgeS005G012082E2LogY ^ 2) = N3.frac (99973959233563305954361) (6326280563484478900522041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6326280563484478900522041 - (99973959233563305954361 : Int) * 1) * (6326280563484478900522041 : Int) = (6226306604250915594567680 : Int) * 1 * 6326280563484478900522041 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2)) = N3.frac (6226306604250915594567680) (6326280563484478900522041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (161237076527854485581706784331321464079301327956338147347959585661992126574028289701882727209387199947075447673708113387419344946915143864076985931477472929757861 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6326280563484478900522041 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (158689053443203918225385544499170361280433107574854791809645374273000190745060393769022676013540777825272284025840515693910160289078843487847345303637768567521280 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6226306604250915594567680 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309 : Int) * 6326280563484478900522041 * (158689053443203918225385544499170361280433107574854791809645374273000190745060393769022676013540777825272284025840515693910160289078843487847345303637768567521280 : Int) = (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309 : Int) * 161237076527854485581706784331321464079301327956338147347959585661992126574028289701882727209387199947075447673708113387419344946915143864076985931477472929757861 * (6226306604250915594567680 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))) = N3.frac (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309) (158689053443203918225385544499170361280433107574854791809645374273000190745060393769022676013540777825272284025840515693910160289078843487847345303637768567521280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (158689053443203918225385544499170361280433107574854791809645374273000190745060393769022676013540777825272284025840515693910160289078843487847345303637768567521280 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309 : Int) * (79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640 : Int) = (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309 : Int) * 1 * 158689053443203918225385544499170361280433107574854791809645374273000190745060393769022676013540777825272284025840515693910160289078843487847345303637768567521280 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2)))) = N3.frac (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309) (79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G012082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G012082E2LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G012082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((707849108523 : Int) * 1099511627776 - (1415698217045 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G012082E2LogUp - q11EdgeS005G012082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1415698217045 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1415698217045 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1415698217045 : Int) = (1 : Int) * 1099511627776 * (1415698217045 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G012082E2LogUp - q11EdgeS005G012082E2LogDown) / q11EdgeS005G012082E2LogDown) = N3.frac (1) (1415698217045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((826720469971903301652985411292812895946214994649037701116596196599219009899676140109504468673782242972745766441626606219490156428054269032 : Int) * 79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640 - (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309 : Int) * 3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695) * (174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408 : Int) = (44120701045495323762653426131436438429733828679063107492738221879682648020016064605085689882767137097760639706613817633875700879726900424585790520641327322273941 : Int) * 3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 * 79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) = N3.frac (44120701045495323762653426131436438429733828679063107492738221879682648020016064605085689882767137097760639706613817633875700879726900424585790520641327322273941) (174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G012082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((44120701045495323762653426131436438429733828679063107492738221879682648020016064605085689882767137097760639706613817633875700879726900424585790520641327322273941 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408) * (83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 : Int) = (78732995044406380032681424198737923241394154269356556478483911911183090075697181759857769579778909456212347109309241228289203699739308445076927402542440232557868315715977661593 : Int) * 174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) + ((q11EdgeS005G012082E2LogK : Rat) * L2.lo)) = N3.frac (78732995044406380032681424198737923241394154269356556478483911911183090075697181759857769579778909456212347109309241228289203699739308445076927402542440232557868315715977661593) (83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (872789793937621550239620494745436987042382091661701354953049558501501049097832165729624718074474278038997562142122836316505881589933639183160399170007727121367040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((826720469971903301652985411292812895946214994649037701116596196599219009899676140109504468673782242972745766441626606219490156428054269032 : Int) * 79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640 + (315692886309452301112919652964573187388341475685451810612162261077365732683974948537534531275447606503197902634317875709866319760923586101258746182309 : Int) * 3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695) * (872789793937621550239620494745436987042382091661701354953049558501501049097832165729624718074474278038997562142122836316505881589933639183160399170007727121367040 : Int) = (220603505234421862312075081281666424513889753517859049928771049231880809843782369144475898281661445176863045876139442027333497664251561157669271497434329027380503 : Int) * 3270814703852502050045197358659323031702303892315436859795897594230790242244800158898404262565327860969477636007404092981627483786521027695 * 79344526721601959112692772249585180640216553787427395904822687136500095372530196884511338006770388912636142012920257846955080144539421743923672651818884283760640 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) = N3.frac (220603505234421862312075081281666424513889753517859049928771049231880809843782369144475898281661445176863045876139442027333497664251561157669271497434329027380503) (872789793937621550239620494745436987042382091661701354953049558501501049097832165729624718074474278038997562142122836316505881589933639183160399170007727121367040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (872789793937621550239620494745436987042382091661701354953049558501501049097832165729624718074474278038997562142122836316505881589933639183160399170007727121367040 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1415698217045 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((220603505234421862312075081281666424513889753517859049928771049231880809843782369144475898281661445176863045876139442027333497664251561157669271497434329027380503 : Int) * 1415698217045 + (1 : Int) * 872789793937621550239620494745436987042382091661701354953049558501501049097832165729624718074474278038997562142122836316505881589933639183160399170007727121367040) * (174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408 : Int) = (44120701047007674135529983338867761655767345719193245668207552701211592960355092064067844716320250449832338336529157247970205680411309971829618074912545182410603 : Int) * 872789793937621550239620494745436987042382091661701354953049558501501049097832165729624718074474278038997562142122836316505881589933639183160399170007727121367040 * 1415698217045 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) + ((q11EdgeS005G012082E2LogUp - q11EdgeS005G012082E2LogDown) / q11EdgeS005G012082E2LogDown)) = N3.frac (44120701047007674135529983338867761655767345719193245668207552701211592960355092064067844716320250449832338336529157247970205680411309971829618074912545182410603) (174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G012082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((44120701047007674135529983338867761655767345719193245668207552701211592960355092064067844716320250449832338336529157247970205680411309971829618074912545182410603 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408) * (83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 : Int) = (78732995045127524886774553912854423874672734524425919868871355091201174225691859003415916554043378500524644726997532048269016471113454961164997666686004737168547026574323430247 : Int) * 174557958787524310047924098949087397408476418332340270990609911700300209819566433145924943614894855607799512428424567263301176317986727836632079834001545424273408 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) + ((q11EdgeS005G012082E2LogUp - q11EdgeS005G012082E2LogDown) / q11EdgeS005G012082E2LogDown)) + ((q11EdgeS005G012082E2LogK : Rat) * L2.hi)) = N3.frac (78732995045127524886774553912854423874672734524425919868871355091201174225691859003415916554043378500524644726997532048269016471113454961164997666686004737168547026574323430247) (83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1040032362194 : Int) * 83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 ≤ (78732995044406380032681424198737923241394154269356556478483911911183090075697181759857769579778909456212347109309241228289203699739308445076927402542440232557868315715977661593 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (78732995044406380032681424198737923241394154269356556478483911911183090075697181759857769579778909456212347109309241228289203699739308445076927402542440232557868315715977661593 : Int) * 1099511627776 < ((1040032362194 : Int)+1) * 83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) + ((q11EdgeS005G012082E2LogK : Rat) * L2.lo))) = N3.frac (1040032362194) 1099511627776 := root129_rdn_cert (1040032362194 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1040032362204 : Int)-1) * 83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 < (78732995045127524886774553912854423874672734524425919868871355091201174225691859003415916554043378500524644726997532048269016471113454961164997666686004737168547026574323430247 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (78732995045127524886774553912854423874672734524425919868871355091201174225691859003415916554043378500524644726997532048269016471113454961164997666686004737168547026574323430247 : Int) * 1099511627776 ≤ (1040032362204 : Int) * 83235721009981303237878846621078203872907838026209006781868892526769738111289230893099281127402713588618999685489925033236110838883747022930183331490299904000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) + ((q11EdgeS005G012082E2LogUp - q11EdgeS005G012082E2LogDown) / q11EdgeS005G012082E2LogDown)) + ((q11EdgeS005G012082E2LogK : Rat) * L2.hi))) = N3.frac (1040032362204) 1099511627776 := root129_rup_cert (1040032362204 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G012082E2LogPositive.lo = N3.frac (520016181097) (549755813888) := by simp only [q11EdgeS005G012082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G012082E2LogPositive.hi = N3.frac (260008090551) (274877906944) := by simp only [q11EdgeS005G012082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1040032362194 : Int) * 549755813888 = (520016181097 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) + ((q11EdgeS005G012082E2LogK : Rat) * L2.lo))) = q11EdgeS005G012082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1040032362204 : Int) * 274877906944 = (260008090551 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082E2LogY * q11EdgeS005G012082E2LogP6) / ((1 : Rat) - (q11EdgeS005G012082E2LogY ^ 2))))) + ((q11EdgeS005G012082E2LogUp - q11EdgeS005G012082E2LogDown) / q11EdgeS005G012082E2LogDown)) + ((q11EdgeS005G012082E2LogK : Rat) * L2.hi))) = q11EdgeS005G012082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G012082E2LogValue : QI := ⟨((520016181097 : Rat) / 549755813888), ((260008090551 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082E2LogValue_exact : logI q11EdgeS005G012082E2LogArgument = q11EdgeS005G012082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082E2LogArgument q11EdgeS005G012082E2LogK q11EdgeS005G012082E2LogPositive q11EdgeS005G012082E2LogValue q11EdgeS005G012082E2LogK_exact q11EdgeS005G012082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E2LogArgument = N3.frac (1649572555691690254338960837711555964432721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (1649572555691690254338960837711555964432721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082E2LogPositive.lo = N3.frac (520016181097) (549755813888) := by simp only [q11EdgeS005G012082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082E2LogPositive.hi = N3.frac (260008090551) (274877906944) := by simp only [q11EdgeS005G012082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082E2LogValue.lo = N3.frac (520016181097) (549755813888) := by simp only [q11EdgeS005G012082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082E2LogValue.hi = N3.frac (260008090551) (274877906944) := by simp only [q11EdgeS005G012082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (520016181097 : Int) * 549755813888 = (520016181097 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082E2LogPositive.lo = q11EdgeS005G012082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (260008090551 : Int) * 274877906944 = (260008090551 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082E2LogPositive.hi = q11EdgeS005G012082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082E2AtanMagnitude : Rat := ((921996209889373080439 : Rat) / 894145147412500000000)
def q11EdgeS005G012082E2AtanReduced : Rat := ((894145147412500000000 : Rat) / 921996209889373080439)
def q11EdgeS005G012082E2AtanRatio : Rat := ((810591959981880758683 : Rat) / 6370420281794992321756)
def q11EdgeS005G012082E2AtanDown : Rat := ((139905256789 : Rat) / 1099511627776)
def q11EdgeS005G012082E2AtanUp : Rat := ((69952628395 : Rat) / 549755813888)
def q11EdgeS005G012082E2AtanIndex : Nat := 3
theorem q11EdgeS005G012082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082E2AtanArgument = q11EdgeS005G012082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082E2AtanArgument = N3.frac (-921996209889373080439) (894145147412500000000) := by simp only [q11EdgeS005G012082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-921996209889373080439 : Int) * 1 < (0 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G012082E2AtanArgument) = N3.frac (921996209889373080439) (894145147412500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-921996209889373080439) (894145147412500000000))
  have hBridge8 : q11EdgeS005G012082E2AtanMagnitude = N3.frac (921996209889373080439) (894145147412500000000) := by simp only [q11EdgeS005G012082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (921996209889373080439 : Int) * 894145147412500000000 = (921996209889373080439 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G012082E2AtanArgument) = q11EdgeS005G012082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G012082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082E2AtanMagnitude = q11EdgeS005G012082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G012082E2AtanMagnitude = N3.frac (921996209889373080439) (894145147412500000000) := by simp only [q11EdgeS005G012082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 894145147412500000000 < (921996209889373080439 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 894145147412500000000 * (921996209889373080439 : Int) = (894145147412500000000 : Int) * 1 * (921996209889373080439 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G012082E2AtanMagnitude) = N3.frac (894145147412500000000) (921996209889373080439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G012082E2AtanReduced = N3.frac (894145147412500000000) (921996209889373080439) := by simp only [q11EdgeS005G012082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (894145147412500000000 : Int) * 921996209889373080439 = (894145147412500000000 : Int) * 921996209889373080439 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G012082E2AtanMagnitude) = q11EdgeS005G012082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G012082E2AtanIndex_exact : atIdx q11EdgeS005G012082E2AtanReduced = q11EdgeS005G012082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G012082E2AtanReduced = N3.frac (894145147412500000000) (921996209889373080439) := by simp only [q11EdgeS005G012082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (921996209889373080439 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 921996209889373080439 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (921996209889373080439 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 921996209889373080439 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (921996209889373080439 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 921996209889373080439 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G012082E2AtanIndex]
theorem q11EdgeS005G012082E2AtanRatio_exact : (q11EdgeS005G012082E2AtanReduced - (q11EdgeS005G012082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082E2AtanReduced * ((q11EdgeS005G012082E2AtanIndex : Rat) / 4)) = q11EdgeS005G012082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G012082E2AtanReduced = N3.frac (894145147412500000000) (921996209889373080439) := by simp only [q11EdgeS005G012082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G012082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G012082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G012082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3687984839557492321756 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((894145147412500000000 : Int) * 4 - (3 : Int) * 921996209889373080439) * (3687984839557492321756 : Int) = (810591959981880758683 : Int) * 921996209889373080439 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082E2AtanReduced - ((q11EdgeS005G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (810591959981880758683) (3687984839557492321756) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (894145147412500000000 : Int) * (3 : Int) * (921996209889373080439 : Int) = (670608860559375000000 : Int) * 921996209889373080439 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082E2AtanReduced * ((q11EdgeS005G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (670608860559375000000) (921996209889373080439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 921996209889373080439 + (670608860559375000000 : Int) * 1) * (921996209889373080439 : Int) = (1592605070448748080439 : Int) * 1 * 921996209889373080439 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082E2AtanReduced * ((q11EdgeS005G012082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1592605070448748080439) (921996209889373080439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3687984839557492321756 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (921996209889373080439 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6370420281794992321756 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1592605070448748080439 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (810591959981880758683 : Int) * 921996209889373080439 * (6370420281794992321756 : Int) = (810591959981880758683 : Int) * 3687984839557492321756 * (1592605070448748080439 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082E2AtanReduced - ((q11EdgeS005G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082E2AtanReduced * ((q11EdgeS005G012082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (810591959981880758683) (6370420281794992321756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082E2AtanRatio = N3.frac (810591959981880758683) (6370420281794992321756) := by simp only [q11EdgeS005G012082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6370420281794992321756 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6370420281794992321756 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (810591959981880758683 : Int) * 6370420281794992321756 = (810591959981880758683 : Int) * 6370420281794992321756 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082E2AtanReduced - ((q11EdgeS005G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082E2AtanReduced * ((q11EdgeS005G012082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082E2AtanDown_exact : rdn q11EdgeS005G012082E2AtanRatio = q11EdgeS005G012082E2AtanDown := by
  have hBridge1 : q11EdgeS005G012082E2AtanRatio = N3.frac (810591959981880758683) (6370420281794992321756) := by simp only [q11EdgeS005G012082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6370420281794992321756 : Nat) := by decide +kernel
  have hInt3 : (139905256789 : Int) * 6370420281794992321756 ≤ (810591959981880758683 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (810591959981880758683 : Int) * 1099511627776 < ((139905256789 : Int)+1) * 6370420281794992321756 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082E2AtanRatio) = N3.frac (139905256789) 1099511627776 := root129_rdn_cert (139905256789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (139905256789 : Int) * 1099511627776 = (139905256789 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082E2AtanRatio) = q11EdgeS005G012082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082E2AtanUp_exact : rup q11EdgeS005G012082E2AtanRatio = q11EdgeS005G012082E2AtanUp := by
  have hBridge1 : q11EdgeS005G012082E2AtanRatio = N3.frac (810591959981880758683) (6370420281794992321756) := by simp only [q11EdgeS005G012082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6370420281794992321756 : Nat) := by decide +kernel
  have hInt3 : ((139905256790 : Int)-1) * 6370420281794992321756 < (810591959981880758683 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (810591959981880758683 : Int) * 1099511627776 ≤ (139905256790 : Int) * 6370420281794992321756 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082E2AtanRatio) = N3.frac (139905256790) 1099511627776 := root129_rup_cert (139905256790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082E2AtanUp = N3.frac (69952628395) (549755813888) := by simp only [q11EdgeS005G012082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (139905256790 : Int) * 549755813888 = (69952628395 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082E2AtanRatio) = q11EdgeS005G012082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082E2AtanH0 : Rat := ((8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G012082E2AtanH1 : Rat := ((2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G012082E2AtanH2 : Rat := ((1210440668444492085155261915846691487923596062276624697303244085788800671693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G012082E2AtanH3 : Rat := ((142890756474701824177786598342266911179729926652815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G012082E2AtanH4 : Rat := ((13122022687866156646453247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G012082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082E2AtanP1 : Rat := ((19573480877196030590521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G012082E2AtanP2 : Rat := ((383121153649958691158778049926254011975051441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G012082E2AtanP3 : Rat := ((7499014574616748659227379307673995686538014775973708496498581990761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G012082E2AtanP4 : Rat := ((146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G012082E2AtanP5 : Rat := ((2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G012082E2AtanP6 : Rat := ((56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G012082E2AtanH6_exact : hsum (-q11EdgeS005G012082E2AtanDown ^ 2) 6 0 = q11EdgeS005G012082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge8 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (-19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082E2AtanH5_exact : hsum (-q11EdgeS005G012082E2AtanDown ^ 2) 5 1 = q11EdgeS005G012082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge8 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (-19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-19573480877196030590521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH6)) = q11EdgeS005G012082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E2AtanDown ^ 2) 5 0 q11EdgeS005G012082E2AtanH6 q11EdgeS005G012082E2AtanH5 q11EdgeS005G012082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d66491ade254b11 : q11EdgeS005G012082E2AtanH4 = N3.frac (13122022687866156646453247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanH4_exact : hsum (-q11EdgeS005G012082E2AtanDown ^ 2) 4 2 = q11EdgeS005G012082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge8 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (-19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E2AtanH4 = N3.frac (13122022687866156646453247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d66491ade254b11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19573480877196030590521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19573480877196030590521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH5) = N3.frac (-19573480877196030590521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19573480877196030590521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13122022687866156646453247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH5)) = N3.frac (13122022687866156646453247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13122022687866156646453247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13122022687866156646453247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH5)) = q11EdgeS005G012082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E2AtanDown ^ 2) 4 1 q11EdgeS005G012082E2AtanH5 q11EdgeS005G012082E2AtanH4 q11EdgeS005G012082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fab46554b0ac0735 : q11EdgeS005G012082E2AtanH3 = N3.frac (142890756474701824177786598342266911179729926652815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanH3_exact : hsum (-q11EdgeS005G012082E2AtanDown ^ 2) 3 3 = q11EdgeS005G012082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge8 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (-19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E2AtanH3 = N3.frac (142890756474701824177786598342266911179729926652815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fab46554b0ac0735
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E2AtanH4 = N3.frac (13122022687866156646453247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d66491ade254b11
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19573480877196030590521 : Int) * (13122022687866156646453247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-256843660151080674911171442377872538029627871687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH4) = N3.frac (-256843660151080674911171442377872538029627871687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-256843660151080674911171442377872538029627871687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142890756474701824177786598342266911179729926652815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH4)) = N3.frac (142890756474701824177786598342266911179729926652815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142890756474701824177786598342266911179729926652815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142890756474701824177786598342266911179729926652815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH4)) = q11EdgeS005G012082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E2AtanDown ^ 2) 3 2 q11EdgeS005G012082E2AtanH4 q11EdgeS005G012082E2AtanH3 q11EdgeS005G012082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1fb2ff7320b04f1f : q11EdgeS005G012082E2AtanH2 = N3.frac (1210440668444492085155261915846691487923596062276624697303244085788800671693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanH2_exact : hsum (-q11EdgeS005G012082E2AtanDown ^ 2) 2 4 = q11EdgeS005G012082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge8 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (-19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E2AtanH2 = N3.frac (1210440668444492085155261915846691487923596062276624697303244085788800671693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fb2ff7320b04f1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E2AtanH3 = N3.frac (142890756474701824177786598342266911179729926652815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fab46554b0ac0735
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19573480877196030590521 : Int) * (142890756474701824177786598342266911179729926652815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2796869489385651049192650433630208708970055651635848135005802341396966615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH3) = N3.frac (-2796869489385651049192650433630208708970055651635848135005802341396966615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2796869489385651049192650433630208708970055651635848135005802341396966615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1210440668444492085155261915846691487923596062276624697303244085788800671693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH3)) = N3.frac (1210440668444492085155261915846691487923596062276624697303244085788800671693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1210440668444492085155261915846691487923596062276624697303244085788800671693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1210440668444492085155261915846691487923596062276624697303244085788800671693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH3)) = q11EdgeS005G012082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E2AtanDown ^ 2) 2 3 q11EdgeS005G012082E2AtanH3 q11EdgeS005G012082E2AtanH2 q11EdgeS005G012082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_303225ffac224866 : q11EdgeS005G012082E2AtanH1 = N3.frac (2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanH1_exact : hsum (-q11EdgeS005G012082E2AtanDown ^ 2) 1 5 = q11EdgeS005G012082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge8 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (-19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E2AtanH1 = N3.frac (2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_303225ffac224866
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E2AtanH2 = N3.frac (1210440668444492085155261915846691487923596062276624697303244085788800671693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fb2ff7320b04f1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19573480877196030590521 : Int) * (1210440668444492085155261915846691487923596062276624697303244085788800671693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-23692537276778646563790182439714495713925032702125781272988918614317485222493870094521340238822053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH2) = N3.frac (-23692537276778646563790182439714495713925032702125781272988918614317485222493870094521340238822053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-23692537276778646563790182439714495713925032702125781272988918614317485222493870094521340238822053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH2)) = N3.frac (2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH2)) = q11EdgeS005G012082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E2AtanDown ^ 2) 1 4 q11EdgeS005G012082E2AtanH2 q11EdgeS005G012082E2AtanH1 q11EdgeS005G012082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_db4e7191a38721ee : q11EdgeS005G012082E2AtanH0 = N3.frac (8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanH0_exact : hsum (-q11EdgeS005G012082E2AtanDown ^ 2) 0 6 = q11EdgeS005G012082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge8 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (-19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E2AtanH0 = N3.frac (8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_db4e7191a38721ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E2AtanH1 = N3.frac (2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_303225ffac224866
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19573480877196030590521 : Int) * (2443372489211872498602459888186118196652198690619808168015844138420346298054145965181999870172923227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-47825304693455450904680426914355742698137876872495688568641752255059074364019405308985452790233152406663373553573606931267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH1) = N3.frac (-47825304693455450904680426914355742698137876872495688568641752255059074364019405308985452790233152406663373553573606931267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-47825304693455450904680426914355742698137876872495688568641752255059074364019405308985452790233152406663373553573606931267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH1)) = N3.frac (8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082E2AtanDown ^ 2)) * q11EdgeS005G012082E2AtanH1)) = q11EdgeS005G012082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E2AtanDown ^ 2) 0 5 q11EdgeS005G012082E2AtanH1 q11EdgeS005G012082E2AtanH0 q11EdgeS005G012082E2AtanH1_exact hBridge33
theorem q11EdgeS005G012082E2AtanP0_exact : (q11EdgeS005G012082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G012082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_473a539aff3f5eaf : q11EdgeS005G012082E2AtanP1 = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanP1_exact : (q11EdgeS005G012082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G012082E2AtanP1 = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_473a539aff3f5eaf
  have hBridge2 : q11EdgeS005G012082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge10 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19573480877196030590521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E2AtanP0 * (q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19573480877196030590521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19573480877196030590521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E2AtanP0 * (q11EdgeS005G012082E2AtanDown ^ 2)) = q11EdgeS005G012082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2AtanDown ^ 2) 0 q11EdgeS005G012082E2AtanP0 q11EdgeS005G012082E2AtanP1 q11EdgeS005G012082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d73476e7978c64e6 : q11EdgeS005G012082E2AtanP2 = N3.frac (383121153649958691158778049926254011975051441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanP2_exact : (q11EdgeS005G012082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G012082E2AtanP2 = N3.frac (383121153649958691158778049926254011975051441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d73476e7978c64e6
  have hBridge2 : q11EdgeS005G012082E2AtanP1 = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_473a539aff3f5eaf
  have hBridge3 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge10 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19573480877196030590521 : Int) * (19573480877196030590521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (383121153649958691158778049926254011975051441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E2AtanP1 * (q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (383121153649958691158778049926254011975051441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (383121153649958691158778049926254011975051441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (383121153649958691158778049926254011975051441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E2AtanP1 * (q11EdgeS005G012082E2AtanDown ^ 2)) = q11EdgeS005G012082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2AtanDown ^ 2) 1 q11EdgeS005G012082E2AtanP1 q11EdgeS005G012082E2AtanP2 q11EdgeS005G012082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0ec90b25066164d2 : q11EdgeS005G012082E2AtanP3 = N3.frac (7499014574616748659227379307673995686538014775973708496498581990761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanP3_exact : (q11EdgeS005G012082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G012082E2AtanP3 = N3.frac (7499014574616748659227379307673995686538014775973708496498581990761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0ec90b25066164d2
  have hBridge2 : q11EdgeS005G012082E2AtanP2 = N3.frac (383121153649958691158778049926254011975051441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d73476e7978c64e6
  have hBridge3 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge10 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (383121153649958691158778049926254011975051441 : Int) * (19573480877196030590521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7499014574616748659227379307673995686538014775973708496498581990761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E2AtanP2 * (q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (7499014574616748659227379307673995686538014775973708496498581990761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7499014574616748659227379307673995686538014775973708496498581990761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7499014574616748659227379307673995686538014775973708496498581990761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E2AtanP2 * (q11EdgeS005G012082E2AtanDown ^ 2)) = q11EdgeS005G012082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2AtanDown ^ 2) 2 q11EdgeS005G012082E2AtanP2 q11EdgeS005G012082E2AtanP3 q11EdgeS005G012082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_db48dab8a905f410 : q11EdgeS005G012082E2AtanP4 = N3.frac (146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanP4_exact : (q11EdgeS005G012082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G012082E2AtanP4 = N3.frac (146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db48dab8a905f410
  have hBridge2 : q11EdgeS005G012082E2AtanP3 = N3.frac (7499014574616748659227379307673995686538014775973708496498581990761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0ec90b25066164d2
  have hBridge3 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge10 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7499014574616748659227379307673995686538014775973708496498581990761 : Int) * (19573480877196030590521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E2AtanP3 * (q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E2AtanP3 * (q11EdgeS005G012082E2AtanDown ^ 2)) = q11EdgeS005G012082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2AtanDown ^ 2) 3 q11EdgeS005G012082E2AtanP3 q11EdgeS005G012082E2AtanP4 q11EdgeS005G012082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7116fdf67d720cd : q11EdgeS005G012082E2AtanP5 = N3.frac (2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanP5_exact : (q11EdgeS005G012082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G012082E2AtanP5 = N3.frac (2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7116fdf67d720cd
  have hBridge2 : q11EdgeS005G012082E2AtanP4 = N3.frac (146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db48dab8a905f410
  have hBridge3 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge10 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146781818374075255740690205330507832081926908072452476157636565653115956265885014596176481 : Int) * (19573480877196030590521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E2AtanP4 * (q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E2AtanP4 * (q11EdgeS005G012082E2AtanDown ^ 2)) = q11EdgeS005G012082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2AtanDown ^ 2) 4 q11EdgeS005G012082E2AtanP4 q11EdgeS005G012082E2AtanP5 q11EdgeS005G012082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c5eb8add91249b22 : q11EdgeS005G012082E2AtanP6 = N3.frac (56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanP6_exact : (q11EdgeS005G012082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G012082E2AtanP6 = N3.frac (56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c5eb8add91249b22
  have hBridge2 : q11EdgeS005G012082E2AtanP5 = N3.frac (2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7116fdf67d720cd
  have hBridge3 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139905256789 : Int) * (139905256789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19573480877196030590521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E2AtanDown ^ 2) = (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanDown) := pow_two q11EdgeS005G012082E2AtanDown
  have hBridge10 : (q11EdgeS005G012082E2AtanDown ^ 2) = N3.frac (19573480877196030590521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2873031115065022977332900345278040112153383624767721113203800296081110354482551367629615277668627016919161736601 : Int) * (19573480877196030590521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E2AtanP5 * (q11EdgeS005G012082E2AtanDown ^ 2)) = N3.frac (56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E2AtanP5 * (q11EdgeS005G012082E2AtanDown ^ 2)) = q11EdgeS005G012082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E2AtanDown ^ 2) 5 q11EdgeS005G012082E2AtanP5 q11EdgeS005G012082E2AtanP6 q11EdgeS005G012082E2AtanP5_exact hBridge19
def q11EdgeS005G012082E2AtanSeries : QI := ⟨((19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851 : Rat) / (45045 * 2 ^ 520)), ((19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G012082E2AtanShifted : QI := ⟨((11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G012082E2AtanPositive : QI := ⟨((11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G012082E2AtanValue : QI := ⟨((-880414426073 : Rat) / 1099511627776), ((-880414426071 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_528118dbc4692e57 : q11EdgeS005G012082E2AtanSeries.lo = N3.frac (19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1359bbdf6cef5d50 : q11EdgeS005G012082E2AtanSeries.hi = N3.frac (19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanSeries_exact : atser q11EdgeS005G012082E2AtanRatio = q11EdgeS005G012082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082E2AtanRatio q11EdgeS005G012082E2AtanDown q11EdgeS005G012082E2AtanUp q11EdgeS005G012082E2AtanH0 q11EdgeS005G012082E2AtanP6 q11EdgeS005G012082E2AtanSeries
    q11EdgeS005G012082E2AtanDown_exact q11EdgeS005G012082E2AtanUp_exact q11EdgeS005G012082E2AtanH0_exact q11EdgeS005G012082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E2AtanDown = N3.frac (139905256789) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082E2AtanUp = N3.frac (69952628395) (549755813888) := by simp only [q11EdgeS005G012082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082E2AtanH0 = N3.frac (8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_db4e7191a38721ee
  have hBridge7 : q11EdgeS005G012082E2AtanP6 = N3.frac (56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c5eb8add91249b22
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (139905256789 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (139905256789 : Int) * (8899670522877682812253079504076080401854292695280763783389592918158284935924335334082735696325444433518741117331996457616573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1245110689840696113085558763673796800814035131295222185567172170045110714908324545988991241366028027185990114864345742968885000467164097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanH0) = N3.frac (1245110689840696113085558763673796800814035131295222185567172170045110714908324545988991241366028027185990114864345742968885000467164097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (139905256789 : Int) * (56235219590314415844462532924805417435559688667354885637055205150351332026653045129371053640301065705402192044511742412423201889359121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7867602837368741725968060952534269154180316102943178476445936330328978460757094071033462985609813836784655102510908240335890404072377790144322469 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanP6) = N3.frac (7867602837368741725968060952534269154180316102943178476445936330328978460757094071033462985609813836784655102510908240335890404072377790144322469) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7867602837368741725968060952534269154180316102943178476445936330328978460757094071033462985609813836784655102510908240335890404072377790144322469 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7867602837368741725968060952534269154180316102943178476445936330328978460757094071033462985609813836784655102510908240335890404072377790144322469 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanP6) / (13 : Rat)) = N3.frac (7867602837368741725968060952534269154180316102943178476445936330328978460757094071033462985609813836784655102510908240335890404072377790144322469) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1245110689840696113085558763673796800814035131295222185567172170045110714908324545988991241366028027185990114864345742968885000467164097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7867602837368741725968060952534269154180316102943178476445936330328978460757094071033462985609813836784655102510908240335890404072377790144322469 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanH0) - ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanP6) / (13 : Rat))) = N3.frac (19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1245110689840696113085558763673796800814035131295222185567172170045110714908324545988991241366028027185990114864345742968885000467164097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7867602837368741725968060952534269154180316102943178476445936330328978460757094071033462985609813836784655102510908240335890404072377790144322469 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19568203995973059732668586271927621436423194206080912854021633305045278231519537917528178923106524426011901868492062234127208694514068555724610771011907445075021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanH0) + ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanP6) / (13 : Rat))) = N3.frac (19568203995973059732668586271927621436423194206080912854021633305045278231519537917528178923106524426011901868492062234127208694514068555724610771011907445075021) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((69952628395 : Int) * 1099511627776 - (139905256789 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082E2AtanUp - q11EdgeS005G012082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19568203995973059732668586271927621436423194206080912854021633305045278231519537917528178923106524426011901868492062234127208694514068555724610771011907445075021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanH0) + ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G012082E2AtanUp - q11EdgeS005G012082E2AtanDown)) = N3.frac (19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082E2AtanSeries.lo = N3.frac (19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_528118dbc4692e57
  have hBridge52 : q11EdgeS005G012082E2AtanSeries.hi = N3.frac (19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1359bbdf6cef5d50
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanH0) - ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanP6) / (13 : Rat))) = q11EdgeS005G012082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanH0) + ((q11EdgeS005G012082E2AtanDown * q11EdgeS005G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G012082E2AtanUp - q11EdgeS005G012082E2AtanDown)) = q11EdgeS005G012082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4ace816cbb997573 : q11EdgeS005G012082E2AtanShifted.lo = N3.frac (11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c69f2158438bf21e : q11EdgeS005G012082E2AtanShifted.hi = N3.frac (11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanShifted_exact : atanS q11EdgeS005G012082E2AtanReduced = q11EdgeS005G012082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082E2AtanReduced q11EdgeS005G012082E2AtanRatio q11EdgeS005G012082E2AtanIndex q11EdgeS005G012082E2AtanSeries q11EdgeS005G012082E2AtanShifted
    q11EdgeS005G012082E2AtanIndex_exact q11EdgeS005G012082E2AtanRatio_exact q11EdgeS005G012082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082E2AtanSeries.lo = N3.frac (19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_528118dbc4692e57
  have hBridge9 : q11EdgeS005G012082E2AtanSeries.hi = N3.frac (19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1359bbdf6cef5d50
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19568203995918537245005620891766662774022131720842443263428237078203507892750358096795132261194262527521625858603144574266808100408540835224389192926207290364851 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G012082E2AtanSeries.lo) = N3.frac (11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19568203996113678896117570141990205483639227382323358457357976930535728956765862787503315265464843614424396864332956638239572455842394009789084311823529286052941 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G012082E2AtanSeries.hi) = N3.frac (11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082E2AtanShifted.lo = N3.frac (11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ace816cbb997573
  have hBridge21 : q11EdgeS005G012082E2AtanShifted.hi = N3.frac (11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c69f2158438bf21e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G012082E2AtanSeries.lo) = q11EdgeS005G012082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G012082E2AtanSeries.hi) = q11EdgeS005G012082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_59edb4ca76a5ecd4 : q11EdgeS005G012082E2AtanPositive.lo = N3.frac (11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3af46db1a28cb6a9 : q11EdgeS005G012082E2AtanPositive.hi = N3.frac (11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E2AtanPositive_exact : atanP q11EdgeS005G012082E2AtanMagnitude = q11EdgeS005G012082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082E2AtanMagnitude q11EdgeS005G012082E2AtanReduced q11EdgeS005G012082E2AtanShifted q11EdgeS005G012082E2AtanPositive
    q11EdgeS005G012082E2AtanReduced_exact q11EdgeS005G012082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E2AtanMagnitude = N3.frac (921996209889373080439) (894145147412500000000) := by simp only [q11EdgeS005G012082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 894145147412500000000 < (921996209889373080439 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G012082E2AtanShifted.lo = N3.frac (11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ace816cbb997573
  have hBridge24 : q11EdgeS005G012082E2AtanShifted.hi = N3.frac (11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c69f2158438bf21e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11354585479740909597993624655624694703332178508430171254101674781165898886010883439812123328511524779024442358079765931266558021878622058070150960910766352964239636296276826301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082E2AtanShifted.hi) = N3.frac (11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11354585479722299439906222153991638599919285640175678888010357536743015026367081608188312617545542838246024641554057763791120808781319830841048235035670450159067793859277825859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082E2AtanShifted.lo) = N3.frac (11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G012082E2AtanPositive.lo = N3.frac (11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59edb4ca76a5ecd4
  have hBridge46 : q11EdgeS005G012082E2AtanPositive.hi = N3.frac (11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af46db1a28cb6a9
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082E2AtanShifted.hi) = q11EdgeS005G012082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082E2AtanShifted.lo) = q11EdgeS005G012082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G012082E2AtanValue_exact : atanI q11EdgeS005G012082E2AtanArgument = q11EdgeS005G012082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082E2AtanArgument q11EdgeS005G012082E2AtanMagnitude q11EdgeS005G012082E2AtanPositive q11EdgeS005G012082E2AtanValue
    q11EdgeS005G012082E2AtanMagnitude_exact q11EdgeS005G012082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E2AtanArgument = N3.frac (-921996209889373080439) (894145147412500000000) := by simp only [q11EdgeS005G012082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-921996209889373080439 : Int) * 1 < (0 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082E2AtanPositive.lo = N3.frac (11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59edb4ca76a5ecd4
  have hBridge10 : q11EdgeS005G012082E2AtanPositive.hi = N3.frac (11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af46db1a28cb6a9
  have hBridge11 : (-q11EdgeS005G012082E2AtanPositive.hi) = N3.frac (-11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-880414426073 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3509737170559669490565288867804944098008451819877785858485430619020047317305719446867351166529413840551286534696212737744830163721160067240911701517248542422387123960848318464 rfl
  have hInt14 : (-11806787498738197490140471413840100712277519238703047271783224110411607054538757474258238503583868795903010635098205506998539252021675236265360632603499197749460717635499907261 : Int) * 1099511627776 < ((-880414426073 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11235250822708501562909124121554976283151412276523199485742055348568987368599137085604338964352621435334882533956381602116188968389780685767806651009095649577612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G012082E2AtanPositive.hi)) = N3.frac (-880414426073) 1099511627776 := root129_rdn_cert (-880414426073 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G012082E2AtanPositive.lo) = N3.frac (-11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-880414426071 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9226834470201542637426202816966933147933026122220933267245768767794493976587340537245186550553549673743345502226884035578349054841154058865499794210236846256981350771029180415 rfl
  have hInt19 : (-11806787498719587331979343972240703753597254305501755303786107545506718268173818212796482619188362572462234467918087163143671193581110037336952811067848591179245283435869185859 : Int) * 1099511627776 ≤ (-880414426071 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5518153523066628416048210172392987233226837974180052076981717199794540709317515995226503580328485602142823566425710304282670077269786694143218558316107345743018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G012082E2AtanPositive.lo)) = N3.frac (-880414426071) 1099511627776 := root129_rup_cert (-880414426071 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G012082E2AtanValue.lo = N3.frac (-880414426073) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G012082E2AtanValue.hi = N3.frac (-880414426071) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-880414426073 : Int) * 1099511627776 = (-880414426073 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G012082E2AtanPositive.hi)) = q11EdgeS005G012082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-880414426071 : Int) * 1099511627776 = (-880414426071 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G012082E2AtanPositive.lo)) = q11EdgeS005G012082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G012082E2 : EV := ⟨⟨((-158007480711 : Rat) / 549755813888), ((-316014961413 : Rat) / 1099511627776)⟩, ⟨((520016181097 : Rat) / 1099511627776), ((260008090551 : Rat) / 549755813888)⟩, ⟨((-880414426073 : Rat) / 1099511627776), ((-880414426071 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082E2AtU_exact : edge q11EdgeS005G012082E2U q11EdgeS005G012082Y = q11EdgeS005G012082E2 := by
  refine q11Edge082_exact q11EdgeS005G012082E2U q11EdgeS005G012082Y q11EdgeS005G012082E2LogArgument q11EdgeS005G012082E2AtanArgument q11EdgeS005G012082E2LogValue q11EdgeS005G012082E2AtanValue q11EdgeS005G012082E2
    q11EdgeS005G012082E2LogArgument_exact q11EdgeS005G012082E2AtanArgument_exact q11EdgeS005G012082E2LogValue_exact q11EdgeS005G012082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E2U = N3.frac (-921996209889373080439) (800359831592118445000) := by simp only [q11EdgeS005G012082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (800359831592118445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-921996209889373080439 : Int) * 1 < (0 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G012082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082E2LogValue.lo = N3.frac (520016181097) (549755813888) := by simp only [q11EdgeS005G012082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082E2LogValue.hi = N3.frac (260008090551) (274877906944) := by simp only [q11EdgeS005G012082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (520016181097 : Int) * (1099511627776 : Int) = (520016181097 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.lo) = N3.frac (520016181097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (260008090551 : Int) * (549755813888 : Int) = (260008090551 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.hi) = N3.frac (260008090551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082E2AtanValue.lo = N3.frac (-880414426073) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082E2AtanValue.hi = N3.frac (-880414426071) (1099511627776) := by simp only [q11EdgeS005G012082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((260008090551 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-289747723337 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.hi) - (1 : Rat)) = N3.frac (-289747723337) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-921996209889373080439 : Int) * (-289747723337 : Int) * (440002470620187690577071964160000 : Int) = (267146302740788654687414818504943 : Int) * 800359831592118445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.hi) - (1 : Rat))) = N3.frac (267146302740788654687414818504943) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (-880414426073 : Int) * (5500030882752346132213399552 : Int) = (-4920114292407088553038203125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082E2AtanValue.lo) = N3.frac (-4920114292407088553038203125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((267146302740788654687414818504943 : Int) * 5500030882752346132213399552 + (-4920114292407088553038203125 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (-126462840651778429555641431495057 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E2AtanValue.lo)) = N3.frac (-126462840651778429555641431495057) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((520016181097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-579495446679 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.lo) - (1 : Rat)) = N3.frac (-579495446679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-921996209889373080439 : Int) * (-579495446679 : Int) * (880004941240375381154143928320000 : Int) = (534292605486187290424276502412081 : Int) * 800359831592118445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.lo) - (1 : Rat))) = N3.frac (534292605486187290424276502412081) (880004941240375381154143928320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (-880414426071 : Int) * (5500030882752346132213399552 : Int) = (-4920114292395911738695546875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082E2AtanValue.hi) = N3.frac (-4920114292395911738695546875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((534292605486187290424276502412081 : Int) * 5500030882752346132213399552 + (-4920114292395911738695546875 : Int) * 880004941240375381154143928320000) * (880004941240375381154143928320000 : Int) = (-252925681297158587767010997587919 : Int) * 880004941240375381154143928320000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E2AtanValue.hi)) = N3.frac (-252925681297158587767010997587919) (880004941240375381154143928320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt79 : (-316014961422 : Int) * 440002470620187690577071964160000 ≤ (-126462840651778429555641431495057 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-126462840651778429555641431495057 : Int) * 1099511627776 < ((-316014961422 : Int)+1) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E2AtanValue.lo))) = N3.frac (-316014961422) 1099511627776 := root129_rdn_cert (-316014961422 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (880004941240375381154143928320000 : Nat) := by decide +kernel
  have hInt83 : ((-316014961413 : Int)-1) * 880004941240375381154143928320000 < (-252925681297158587767010997587919 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-252925681297158587767010997587919 : Int) * 1099511627776 ≤ (-316014961413 : Int) * 880004941240375381154143928320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E2AtanValue.hi))) = N3.frac (-316014961413) 1099511627776 := root129_rup_cert (-316014961413 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082E2.g.lo = N3.frac (-158007480711) (549755813888) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-316014961422 : Int) * 549755813888 = (-158007480711 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E2AtanValue.lo))) = q11EdgeS005G012082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082E2.g.hi = N3.frac (-316014961413) (1099511627776) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-316014961413 : Int) * 1099511627776 = (-316014961413 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E2AtanValue.hi))) = q11EdgeS005G012082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082E2.l.lo = N3.frac (520016181097) (1099511627776) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (520016181097 : Int) * 1099511627776 = (520016181097 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.lo) = q11EdgeS005G012082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082E2.l.hi = N3.frac (260008090551) (549755813888) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (260008090551 : Int) * 549755813888 = (260008090551 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E2LogValue.hi) = q11EdgeS005G012082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082E2.a.lo = N3.frac (-880414426073) (1099511627776) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-880414426073 : Int) * 1099511627776 = (-880414426073 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082E2AtanValue.lo = q11EdgeS005G012082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082E2.a.hi = N3.frac (-880414426071) (1099511627776) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-880414426071 : Int) * 1099511627776 = (-880414426071 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082E2AtanValue.hi = q11EdgeS005G012082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082E2_exact : edge (q11EdgeS005G012082X - 2) q11EdgeS005G012082Y = q11EdgeS005G012082E2 := by
  rw [q11EdgeS005G012082E2U_exact]
  exact q11EdgeS005G012082E2AtU_exact

end Li2Lean.P0.Q11Data
end
