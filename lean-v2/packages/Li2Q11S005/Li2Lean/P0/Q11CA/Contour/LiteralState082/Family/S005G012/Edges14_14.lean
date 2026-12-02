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

def q11EdgeS005G012082E0U : Rat := ((678723453294863809561 : Rat) / 800359831592118445000)
def q11EdgeS005G012082E0LogArgument : Rat := ((1260161070693826530512053584454825675012721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082E0AtanArgument : Rat := ((678723453294863809561 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082E0U_exact : q11EdgeS005G012082X = q11EdgeS005G012082E0U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E0U = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (678723453294863809561 : Int) * 800359831592118445000 = (678723453294863809561 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082X = q11EdgeS005G012082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G012082E0LogArgument_exact : q11EdgeS005G012082E0U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082E0LogArgument := by
  have hBridge1 : q11EdgeS005G012082E0U = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (678723453294863809561 : Int) * (678723453294863809561 : Int) * (640575860026164198494969842909218025000000 : Int) = (460665526052505175066897334454825675012721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E0U * q11EdgeS005G012082E0U) = N3.frac (460665526052505175066897334454825675012721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0U ^ 2) = (q11EdgeS005G012082E0U * q11EdgeS005G012082E0U) := pow_two q11EdgeS005G012082E0U
  have hBridge8 : (q11EdgeS005G012082E0U ^ 2) = N3.frac (460665526052505175066897334454825675012721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((460665526052505175066897334454825675012721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (1260161070693826530512053584454825675012721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082E0U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (1260161070693826530512053584454825675012721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082E0LogArgument = N3.frac (1260161070693826530512053584454825675012721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1260161070693826530512053584454825675012721 : Int) * 640575860026164198494969842909218025000000 = (1260161070693826530512053584454825675012721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082E0U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082E0AtanArgument_exact : q11EdgeS005G012082E0U / q11EdgeS005G012082Y = q11EdgeS005G012082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G012082E0U = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (678723453294863809561 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (678723453294863809561 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E0U / q11EdgeS005G012082Y) = N3.frac (678723453294863809561) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082E0AtanArgument = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (678723453294863809561 : Int) * 894145147412500000000 = (678723453294863809561 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082E0U / q11EdgeS005G012082Y) = q11EdgeS005G012082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082E0LogK : Int := 1
def q11EdgeS005G012082E0LogDown : Rat := ((1081497006491 : Rat) / 1099511627776)
def q11EdgeS005G012082E0LogUp : Rat := ((270374251623 : Rat) / 274877906944)
def q11EdgeS005G012082E0LogY : Rat := ((-18014621285 : Rat) / 2181008634267)
theorem q11EdgeS005G012082E0LogK_exact : logRed q11EdgeS005G012082E0LogArgument = q11EdgeS005G012082E0LogK := by
  have hBridge1 : q11EdgeS005G012082E0LogArgument = N3.frac (1260161070693826530512053584454825675012721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-171162867165270626805028766510326235502319 : Int) * 1260161070693826530512053584454825675012721 + (336717000139847149038181360424320716971766 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082E0LogArgument.num = (1260161070693826530512053584454825675012721 : Int) ∧ q11EdgeS005G012082E0LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (-171162867165270626805028766510326235502319) (336717000139847149038181360424320716971766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1260161070693826530512053584454825675012721 := by decide +kernel
  have hInt6 : (1260161070693826530512053584454825675012721 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1260161070693826530512053584454825675012721 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 640575860026164198494969842909218025000000 := by decide +kernel
  have hInt9 : (640575860026164198494969842909218025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 640575860026164198494969842909218025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1260161070693826530512053584454825675012721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (1260161070693826530512053584454825675012721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082E0LogArgument / pow2z (1 : Int)) = N3.frac (1260161070693826530512053584454825675012721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1260161070693826530512053584454825675012721 : Int) * 3 ≤ (4 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1281151720052328396989939685818436050000000 ≤ (1260161070693826530512053584454825675012721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1260161070693826530512053584454825675012721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G012082E0LogDown_exact : rdn (q11EdgeS005G012082E0LogArgument / pow2z q11EdgeS005G012082E0LogK) = q11EdgeS005G012082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G012082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogArgument = N3.frac (1260161070693826530512053584454825675012721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1260161070693826530512053584454825675012721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (1260161070693826530512053584454825675012721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E0LogArgument / pow2z q11EdgeS005G012082E0LogK) = N3.frac (1260161070693826530512053584454825675012721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : (1081497006491 : Int) * 1281151720052328396989939685818436050000000 ≤ (1260161070693826530512053584454825675012721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1260161070693826530512053584454825675012721 : Int) * 1099511627776 < ((1081497006491 : Int)+1) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082E0LogArgument / pow2z q11EdgeS005G012082E0LogK)) = N3.frac (1081497006491) 1099511627776 := root129_rdn_cert (1081497006491 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082E0LogDown = N3.frac (1081497006491) (1099511627776) := by simp only [q11EdgeS005G012082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1081497006491 : Int) * 1099511627776 = (1081497006491 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082E0LogArgument / pow2z q11EdgeS005G012082E0LogK)) = q11EdgeS005G012082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082E0LogUp_exact : rup (q11EdgeS005G012082E0LogArgument / pow2z q11EdgeS005G012082E0LogK) = q11EdgeS005G012082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G012082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogArgument = N3.frac (1260161070693826530512053584454825675012721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1260161070693826530512053584454825675012721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (1260161070693826530512053584454825675012721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E0LogArgument / pow2z q11EdgeS005G012082E0LogK) = N3.frac (1260161070693826530512053584454825675012721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : ((1081497006492 : Int)-1) * 1281151720052328396989939685818436050000000 < (1260161070693826530512053584454825675012721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1260161070693826530512053584454825675012721 : Int) * 1099511627776 ≤ (1081497006492 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082E0LogArgument / pow2z q11EdgeS005G012082E0LogK)) = N3.frac (1081497006492) 1099511627776 := root129_rup_cert (1081497006492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082E0LogUp = N3.frac (270374251623) (274877906944) := by simp only [q11EdgeS005G012082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1081497006492 : Int) * 274877906944 = (270374251623 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082E0LogArgument / pow2z q11EdgeS005G012082E0LogK)) = q11EdgeS005G012082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082E0LogY_exact : logCoordinate q11EdgeS005G012082E0LogDown = q11EdgeS005G012082E0LogY := by
  have hBridge1 : q11EdgeS005G012082E0LogDown = N3.frac (1081497006491) (1099511627776) := by simp only [q11EdgeS005G012082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1081497006491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-18014621285 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082E0LogDown - (1 : Rat)) = N3.frac (-18014621285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1081497006491 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2181008634267 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082E0LogDown + (1 : Rat)) = N3.frac (2181008634267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-18014621285 : Int) * 1099511627776 * (2181008634267 : Int) = (-18014621285 : Int) * 1099511627776 * (2181008634267 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082E0LogDown - (1 : Rat)) / (q11EdgeS005G012082E0LogDown + (1 : Rat))) = N3.frac (-18014621285) (2181008634267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082E0LogDown = ((q11EdgeS005G012082E0LogDown - (1 : Rat)) / (q11EdgeS005G012082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082E0LogDown = N3.frac (-18014621285) (2181008634267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-18014621285 : Int) * 2181008634267 = (-18014621285 : Int) * 2181008634267 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082E0LogDown = q11EdgeS005G012082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082E0LogH0 : Rat := ((2315204894124957958259082349663245909098197212381151936336759401295427075964230049640715454920644790796866293864758488179708 : Rat) / 2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933)
def q11EdgeS005G012082E0LogH1 : Rat := ((162241259321216209990725827258777925353027672444254111341995505669703194171727584623457477570868159 : Rat) / 486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197)
def q11EdgeS005G012082E0LogH2 : Rat := ((102322508810883232670063296827101080751059268012223366869743540486330986848 : Rat) / 511587612432448463642149117037936337883582325387875722170617531450948559865)
def q11EdgeS005G012082E0LogH3 : Rat := ((3072983663091632371138365591241351513658615539351 : Rat) / 21509744208386996394790479839661418876698040008557)
def q11EdgeS005G012082E0LogH4 : Rat := ((646021062091847259362484 : Rat) / 5813865032246583359211131)
def q11EdgeS005G012082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082E0LogP1 : Rat := ((324526580041975051225 : Rat) / 4756798662747204566627289)
def q11EdgeS005G012082E0LogP2 : Rat := ((105317501153740439640510025925341374000625 : Rat) / 22627133517913593610104271000163310766396639489521)
def q11EdgeS005G012082E0LogP3 : Rat := ((34178328467990146590048399723526800360266031311788117557015625 : Rat) / 107632718459813832610426177870319073684597839886799827261870181941628138569)
def q11EdgeS005G012082E0LogP4 : Rat := ((11091776049268118834795831372661638712884216314570026594355995968614552717500390625 : Rat) / 511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441)
def q11EdgeS005G012082E0LogP5 : Rat := ((3599576147860471976334133565476529442971851006113372948473456254335973358308597260792854350441884765625 : Rat) / 2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449)
def q11EdgeS005G012082E0LogP6 : Rat := ((1168158136865825680860288788626606414523829058187496177447283596668966216771552763717711760166701097216145026922656494140625 : Rat) / 11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761)
theorem q11EdgeS005G012082E0LogH6_exact : hsum (q11EdgeS005G012082E0LogY ^ 2) 6 0 = q11EdgeS005G012082E0LogH6 := by
  have hBridge1 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge8 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082E0LogH5_exact : hsum (q11EdgeS005G012082E0LogY ^ 2) 5 1 = q11EdgeS005G012082E0LogH5 := by
  have hBridge1 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge8 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (324526580041975051225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4756798662747204566627289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH6)) = q11EdgeS005G012082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 5 0 q11EdgeS005G012082E0LogH6 q11EdgeS005G012082E0LogH5 q11EdgeS005G012082E0LogH6_exact hBridge32
theorem q11EdgeS005G012082E0LogH4_exact : hsum (q11EdgeS005G012082E0LogY ^ 2) 4 2 = q11EdgeS005G012082E0LogH4 := by
  have hBridge1 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge8 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogH4 = N3.frac (646021062091847259362484) (5813865032246583359211131) := by simp only [q11EdgeS005G012082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52324785290219250232900179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (324526580041975051225 : Int) * (1 : Int) * (52324785290219250232900179 : Int) = (324526580041975051225 : Int) * 4756798662747204566627289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH5) = N3.frac (324526580041975051225) (52324785290219250232900179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52324785290219250232900179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5813865032246583359211131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52324785290219250232900179 + (324526580041975051225 : Int) * 9) * (5813865032246583359211131 : Int) = (646021062091847259362484 : Int) * 9 * 52324785290219250232900179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH5)) = N3.frac (646021062091847259362484) (5813865032246583359211131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5813865032246583359211131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5813865032246583359211131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (646021062091847259362484 : Int) * 5813865032246583359211131 = (646021062091847259362484 : Int) * 5813865032246583359211131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH5)) = q11EdgeS005G012082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 4 1 q11EdgeS005G012082E0LogH5 q11EdgeS005G012082E0LogH4 q11EdgeS005G012082E0LogH5_exact hBridge32
theorem q11EdgeS005G012082E0LogH3_exact : hsum (q11EdgeS005G012082E0LogY ^ 2) 3 3 = q11EdgeS005G012082E0LogH3 := by
  have hBridge1 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge8 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogH3 = N3.frac (3072983663091632371138365591241351513658615539351) (21509744208386996394790479839661418876698040008557) := by simp only [q11EdgeS005G012082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E0LogH4 = N3.frac (646021062091847259362484) (5813865032246583359211131) := by simp only [q11EdgeS005G012082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5813865032246583359211131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3072820601198142342112925691380202696671148572651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (324526580041975051225 : Int) * (646021062091847259362484 : Int) * (3072820601198142342112925691380202696671148572651 : Int) = (23294556212861289348557123021259569638138100 : Int) * 4756798662747204566627289 * 5813865032246583359211131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH4) = N3.frac (23294556212861289348557123021259569638138100) (3072820601198142342112925691380202696671148572651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3072820601198142342112925691380202696671148572651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21509744208386996394790479839661418876698040008557 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3072820601198142342112925691380202696671148572651 + (23294556212861289348557123021259569638138100 : Int) * 7) * (21509744208386996394790479839661418876698040008557 : Int) = (3072983663091632371138365591241351513658615539351 : Int) * 7 * 3072820601198142342112925691380202696671148572651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH4)) = N3.frac (3072983663091632371138365591241351513658615539351) (21509744208386996394790479839661418876698040008557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21509744208386996394790479839661418876698040008557 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21509744208386996394790479839661418876698040008557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3072983663091632371138365591241351513658615539351 : Int) * 21509744208386996394790479839661418876698040008557 = (3072983663091632371138365591241351513658615539351 : Int) * 21509744208386996394790479839661418876698040008557 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH4)) = q11EdgeS005G012082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 3 2 q11EdgeS005G012082E0LogH4 q11EdgeS005G012082E0LogH3 q11EdgeS005G012082E0LogH4_exact hBridge32
theorem q11EdgeS005G012082E0LogH2_exact : hsum (q11EdgeS005G012082E0LogY ^ 2) 2 4 = q11EdgeS005G012082E0LogH2 := by
  have hBridge1 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge8 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogH2 = N3.frac (102322508810883232670063296827101080751059268012223366869743540486330986848) (511587612432448463642149117037936337883582325387875722170617531450948559865) := by simp only [q11EdgeS005G012082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E0LogH3 = N3.frac (3072983663091632371138365591241351513658615539351) (21509744208386996394790479839661418876698040008557) := by simp only [q11EdgeS005G012082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21509744208386996394790479839661418876698040008557 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (102317522486489692728429823407587267576716465077575144434123506290189711973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (324526580041975051225 : Int) * (3072983663091632371138365591241351513658615539351 : Int) * (102317522486489692728429823407587267576716465077575144434123506290189711973 : Int) = (997264878707988326694683902762634868560586929644487124006839228254975 : Int) * 4756798662747204566627289 * 21509744208386996394790479839661418876698040008557 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH3) = N3.frac (997264878707988326694683902762634868560586929644487124006839228254975) (102317522486489692728429823407587267576716465077575144434123506290189711973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (102317522486489692728429823407587267576716465077575144434123506290189711973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (511587612432448463642149117037936337883582325387875722170617531450948559865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 102317522486489692728429823407587267576716465077575144434123506290189711973 + (997264878707988326694683902762634868560586929644487124006839228254975 : Int) * 5) * (511587612432448463642149117037936337883582325387875722170617531450948559865 : Int) = (102322508810883232670063296827101080751059268012223366869743540486330986848 : Int) * 5 * 102317522486489692728429823407587267576716465077575144434123506290189711973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH3)) = N3.frac (102322508810883232670063296827101080751059268012223366869743540486330986848) (511587612432448463642149117037936337883582325387875722170617531450948559865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (511587612432448463642149117037936337883582325387875722170617531450948559865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (511587612432448463642149117037936337883582325387875722170617531450948559865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (102322508810883232670063296827101080751059268012223366869743540486330986848 : Int) * 511587612432448463642149117037936337883582325387875722170617531450948559865 = (102322508810883232670063296827101080751059268012223366869743540486330986848 : Int) * 511587612432448463642149117037936337883582325387875722170617531450948559865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH3)) = q11EdgeS005G012082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 2 3 q11EdgeS005G012082E0LogH3 q11EdgeS005G012082E0LogH2 q11EdgeS005G012082E0LogH3_exact hBridge32
theorem q11EdgeS005G012082E0LogH1_exact : hsum (q11EdgeS005G012082E0LogY ^ 2) 1 5 = q11EdgeS005G012082E0LogH1 := by
  have hBridge1 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge8 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogH1 = N3.frac (162241259321216209990725827258777925353027672444254111341995505669703194171727584623457477570868159) (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197) := by simp only [q11EdgeS005G012082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E0LogH2 = N3.frac (102322508810883232670063296827101080751059268012223366869743540486330986848) (511587612432448463642149117037936337883582325387875722170617531450948559865) := by simp only [q11EdgeS005G012082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (511587612432448463642149117037936337883582325387875722170617531450948559865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (324526580041975051225 : Int) * (102322508810883232670063296827101080751059268012223366869743540486330986848 : Int) * (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 : Int) = (6641274769142158965313449526328693091751008691617764338829451284323996984866604885049920257760 : Int) * 4756798662747204566627289 * 511587612432448463642149117037936337883582325387875722170617531450948559865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH2) = N3.frac (6641274769142158965313449526328693091751008691617764338829451284323996984866604885049920257760) (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 + (6641274769142158965313449526328693091751008691617764338829451284323996984866604885049920257760 : Int) * 3) * (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 : Int) = (162241259321216209990725827258777925353027672444254111341995505669703194171727584623457477570868159 : Int) * 3 * 486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH2)) = N3.frac (162241259321216209990725827258777925353027672444254111341995505669703194171727584623457477570868159) (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (162241259321216209990725827258777925353027672444254111341995505669703194171727584623457477570868159 : Int) * 486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 = (162241259321216209990725827258777925353027672444254111341995505669703194171727584623457477570868159 : Int) * 486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH2)) = q11EdgeS005G012082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 1 4 q11EdgeS005G012082E0LogH2 q11EdgeS005G012082E0LogH1 q11EdgeS005G012082E0LogH2_exact hBridge32
theorem q11EdgeS005G012082E0LogH0_exact : hsum (q11EdgeS005G012082E0LogY ^ 2) 0 6 = q11EdgeS005G012082E0LogH0 := by
  have hBridge1 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge8 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082E0LogH0 = N3.frac (2315204894124957958259082349663245909098197212381151936336759401295427075964230049640715454920644790796866293864758488179708) (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933) := by simp only [q11EdgeS005G012082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082E0LogH1 = N3.frac (162241259321216209990725827258777925353027672444254111341995505669703194171727584623457477570868159) (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197) := by simp only [q11EdgeS005G012082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (324526580041975051225 : Int) * (162241259321216209990725827258777925353027672444254111341995505669703194171727584623457477570868159 : Int) * (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 : Int) = (52651601029217503239668643581623048468431067931286590164447099110856502063832255235415629782815701228812699541746444775 : Int) * 4756798662747204566627289 * 486703854139341203495281541427754789979807764306687480732970028655256610524228154055717282951831197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH1) = N3.frac (52651601029217503239668643581623048468431067931286590164447099110856502063832255235415629782815701228812699541746444775) (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 + (52651601029217503239668643581623048468431067931286590164447099110856502063832255235415629782815701228812699541746444775 : Int) * 1) * (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 : Int) = (2315204894124957958259082349663245909098197212381151936336759401295427075964230049640715454920644790796866293864758488179708 : Int) * 1 * 2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH1)) = N3.frac (2315204894124957958259082349663245909098197212381151936336759401295427075964230049640715454920644790796866293864758488179708) (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2315204894124957958259082349663245909098197212381151936336759401295427075964230049640715454920644790796866293864758488179708 : Int) * 2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 = (2315204894124957958259082349663245909098197212381151936336759401295427075964230049640715454920644790796866293864758488179708 : Int) * 2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082E0LogY ^ 2) * q11EdgeS005G012082E0LogH1)) = q11EdgeS005G012082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 0 5 q11EdgeS005G012082E0LogH1 q11EdgeS005G012082E0LogH0 q11EdgeS005G012082E0LogH1_exact hBridge32
theorem q11EdgeS005G012082E0LogP0_exact : (q11EdgeS005G012082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082E0LogP0 := by
  have hBridge1 : q11EdgeS005G012082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082E0LogP1_exact : (q11EdgeS005G012082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082E0LogP1 := by
  have hBridge1 : q11EdgeS005G012082E0LogP1 = N3.frac (324526580041975051225) (4756798662747204566627289) := by simp only [q11EdgeS005G012082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge10 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (324526580041975051225 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 1 * 4756798662747204566627289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E0LogP0 * (q11EdgeS005G012082E0LogY ^ 2)) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (324526580041975051225 : Int) * 4756798662747204566627289 = (324526580041975051225 : Int) * 4756798662747204566627289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E0LogP0 * (q11EdgeS005G012082E0LogY ^ 2)) = q11EdgeS005G012082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 0 q11EdgeS005G012082E0LogP0 q11EdgeS005G012082E0LogP1 q11EdgeS005G012082E0LogP0_exact hBridge19
theorem q11EdgeS005G012082E0LogP2_exact : (q11EdgeS005G012082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082E0LogP2 := by
  have hBridge1 : q11EdgeS005G012082E0LogP2 = N3.frac (105317501153740439640510025925341374000625) (22627133517913593610104271000163310766396639489521) := by simp only [q11EdgeS005G012082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E0LogP1 = N3.frac (324526580041975051225) (4756798662747204566627289) := by simp only [q11EdgeS005G012082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge10 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge9.trans hBridge8
  have hInt11 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22627133517913593610104271000163310766396639489521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (324526580041975051225 : Int) * (324526580041975051225 : Int) * (22627133517913593610104271000163310766396639489521 : Int) = (105317501153740439640510025925341374000625 : Int) * 4756798662747204566627289 * 4756798662747204566627289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E0LogP1 * (q11EdgeS005G012082E0LogY ^ 2)) = N3.frac (105317501153740439640510025925341374000625) (22627133517913593610104271000163310766396639489521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22627133517913593610104271000163310766396639489521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22627133517913593610104271000163310766396639489521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105317501153740439640510025925341374000625 : Int) * 22627133517913593610104271000163310766396639489521 = (105317501153740439640510025925341374000625 : Int) * 22627133517913593610104271000163310766396639489521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E0LogP1 * (q11EdgeS005G012082E0LogY ^ 2)) = q11EdgeS005G012082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 1 q11EdgeS005G012082E0LogP1 q11EdgeS005G012082E0LogP2 q11EdgeS005G012082E0LogP1_exact hBridge19
theorem q11EdgeS005G012082E0LogP3_exact : (q11EdgeS005G012082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082E0LogP3 := by
  have hBridge1 : q11EdgeS005G012082E0LogP3 = N3.frac (34178328467990146590048399723526800360266031311788117557015625) (107632718459813832610426177870319073684597839886799827261870181941628138569) := by simp only [q11EdgeS005G012082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E0LogP2 = N3.frac (105317501153740439640510025925341374000625) (22627133517913593610104271000163310766396639489521) := by simp only [q11EdgeS005G012082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge10 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge9.trans hBridge8
  have hInt11 : (22627133517913593610104271000163310766396639489521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (107632718459813832610426177870319073684597839886799827261870181941628138569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105317501153740439640510025925341374000625 : Int) * (324526580041975051225 : Int) * (107632718459813832610426177870319073684597839886799827261870181941628138569 : Int) = (34178328467990146590048399723526800360266031311788117557015625 : Int) * 22627133517913593610104271000163310766396639489521 * 4756798662747204566627289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E0LogP2 * (q11EdgeS005G012082E0LogY ^ 2)) = N3.frac (34178328467990146590048399723526800360266031311788117557015625) (107632718459813832610426177870319073684597839886799827261870181941628138569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107632718459813832610426177870319073684597839886799827261870181941628138569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (107632718459813832610426177870319073684597839886799827261870181941628138569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34178328467990146590048399723526800360266031311788117557015625 : Int) * 107632718459813832610426177870319073684597839886799827261870181941628138569 = (34178328467990146590048399723526800360266031311788117557015625 : Int) * 107632718459813832610426177870319073684597839886799827261870181941628138569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E0LogP2 * (q11EdgeS005G012082E0LogY ^ 2)) = q11EdgeS005G012082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 2 q11EdgeS005G012082E0LogP2 q11EdgeS005G012082E0LogP3 q11EdgeS005G012082E0LogP2_exact hBridge19
theorem q11EdgeS005G012082E0LogP4_exact : (q11EdgeS005G012082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082E0LogP4 := by
  have hBridge1 : q11EdgeS005G012082E0LogP4 = N3.frac (11091776049268118834795831372661638712884216314570026594355995968614552717500390625) (511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441) := by simp only [q11EdgeS005G012082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E0LogP3 = N3.frac (34178328467990146590048399723526800360266031311788117557015625) (107632718459813832610426177870319073684597839886799827261870181941628138569) := by simp only [q11EdgeS005G012082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge10 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge9.trans hBridge8
  have hInt11 : (107632718459813832610426177870319073684597839886799827261870181941628138569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34178328467990146590048399723526800360266031311788117557015625 : Int) * (324526580041975051225 : Int) * (511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441 : Int) = (11091776049268118834795831372661638712884216314570026594355995968614552717500390625 : Int) * 107632718459813832610426177870319073684597839886799827261870181941628138569 * 4756798662747204566627289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E0LogP3 * (q11EdgeS005G012082E0LogY ^ 2)) = N3.frac (11091776049268118834795831372661638712884216314570026594355995968614552717500390625) (511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11091776049268118834795831372661638712884216314570026594355995968614552717500390625 : Int) * 511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441 = (11091776049268118834795831372661638712884216314570026594355995968614552717500390625 : Int) * 511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E0LogP3 * (q11EdgeS005G012082E0LogY ^ 2)) = q11EdgeS005G012082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 3 q11EdgeS005G012082E0LogP3 q11EdgeS005G012082E0LogP4 q11EdgeS005G012082E0LogP3_exact hBridge19
theorem q11EdgeS005G012082E0LogP5_exact : (q11EdgeS005G012082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082E0LogP5 := by
  have hBridge1 : q11EdgeS005G012082E0LogP5 = N3.frac (3599576147860471976334133565476529442971851006113372948473456254335973358308597260792854350441884765625) (2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449) := by simp only [q11EdgeS005G012082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E0LogP4 = N3.frac (11091776049268118834795831372661638712884216314570026594355995968614552717500390625) (511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441) := by simp only [q11EdgeS005G012082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge10 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge9.trans hBridge8
  have hInt11 : (511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11091776049268118834795831372661638712884216314570026594355995968614552717500390625 : Int) * (324526580041975051225 : Int) * (2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449 : Int) = (3599576147860471976334133565476529442971851006113372948473456254335973358308597260792854350441884765625 : Int) * 511987171237488798482049413709716077770966609205736181030786653520464746135876369850819479468809441 * 4756798662747204566627289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E0LogP4 * (q11EdgeS005G012082E0LogY ^ 2)) = N3.frac (3599576147860471976334133565476529442971851006113372948473456254335973358308597260792854350441884765625) (2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3599576147860471976334133565476529442971851006113372948473456254335973358308597260792854350441884765625 : Int) * 2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449 = (3599576147860471976334133565476529442971851006113372948473456254335973358308597260792854350441884765625 : Int) * 2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E0LogP4 * (q11EdgeS005G012082E0LogY ^ 2)) = q11EdgeS005G012082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 4 q11EdgeS005G012082E0LogP4 q11EdgeS005G012082E0LogP5 q11EdgeS005G012082E0LogP4_exact hBridge19
theorem q11EdgeS005G012082E0LogP6_exact : (q11EdgeS005G012082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082E0LogP6 := by
  have hBridge1 : q11EdgeS005G012082E0LogP6 = N3.frac (1168158136865825680860288788626606414523829058187496177447283596668966216771552763717711760166701097216145026922656494140625) (11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761) := by simp only [q11EdgeS005G012082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082E0LogP5 = N3.frac (3599576147860471976334133565476529442971851006113372948473456254335973358308597260792854350441884765625) (2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449) := by simp only [q11EdgeS005G012082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge10 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge9.trans hBridge8
  have hInt11 : (2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3599576147860471976334133565476529442971851006113372948473456254335973358308597260792854350441884765625 : Int) * (324526580041975051225 : Int) * (11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761 : Int) = (1168158136865825680860288788626606414523829058187496177447283596668966216771552763717711760166701097216145026922656494140625 : Int) * 2435419891486210753262639703410296197013351055667154189993171315453267711382278748158751729643634025749956311355617611435449 * 4756798662747204566627289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082E0LogP5 * (q11EdgeS005G012082E0LogY ^ 2)) = N3.frac (1168158136865825680860288788626606414523829058187496177447283596668966216771552763717711760166701097216145026922656494140625) (11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1168158136865825680860288788626606414523829058187496177447283596668966216771552763717711760166701097216145026922656494140625 : Int) * 11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761 = (1168158136865825680860288788626606414523829058187496177447283596668966216771552763717711760166701097216145026922656494140625 : Int) * 11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082E0LogP5 * (q11EdgeS005G012082E0LogY ^ 2)) = q11EdgeS005G012082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0LogY ^ 2) 5 q11EdgeS005G012082E0LogP5 q11EdgeS005G012082E0LogP6 q11EdgeS005G012082E0LogP5_exact hBridge19
def q11EdgeS005G012082E0LogPositive : QI := ⟨((371979776933 : Rat) / 549755813888), ((185989888467 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082E0LogPositive_exact : logPos q11EdgeS005G012082E0LogArgument q11EdgeS005G012082E0LogK = q11EdgeS005G012082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082E0LogArgument q11EdgeS005G012082E0LogK q11EdgeS005G012082E0LogDown q11EdgeS005G012082E0LogUp q11EdgeS005G012082E0LogY q11EdgeS005G012082E0LogH0 q11EdgeS005G012082E0LogP6 q11EdgeS005G012082E0LogPositive
    q11EdgeS005G012082E0LogDown_exact q11EdgeS005G012082E0LogUp_exact q11EdgeS005G012082E0LogY_exact q11EdgeS005G012082E0LogH0_exact q11EdgeS005G012082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E0LogDown = N3.frac (1081497006491) (1099511627776) := by simp only [q11EdgeS005G012082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082E0LogUp = N3.frac (270374251623) (274877906944) := by simp only [q11EdgeS005G012082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082E0LogY = N3.frac (-18014621285) (2181008634267) := by simp only [q11EdgeS005G012082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082E0LogH0 = N3.frac (2315204894124957958259082349663245909098197212381151936336759401295427075964230049640715454920644790796866293864758488179708) (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933) := by simp only [q11EdgeS005G012082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082E0LogP6 = N3.frac (1168158136865825680860288788626606414523829058187496177447283596668966216771552763717711760166701097216145026922656494140625) (11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761) := by simp only [q11EdgeS005G012082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1081497006491 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2181008634267 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-18014621285 : Int) * 1 < (0 : Int) * 2181008634267 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082E0LogY) = N3.frac (18014621285) (2181008634267) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18014621285) (2181008634267))
  have hInt18 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-18014621285 : Int) * (2315204894124957958259082349663245909098197212381151936336759401295427075964230049640715454920644790796866293864758488179708 : Int) * (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 : Int) = (-41707539364839639084584206440811322336229558657289165205151150838500457175830530550894239236841905634213599648755143172546588641884780 : Int) * 2181008634267 * 2315152242523928740755842681019664286049728781313220649746594954196316219462166217385480039290861975095637481165216741734933 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0) = N3.frac (-41707539364839639084584206440811322336229558657289165205151150838500457175830530550894239236841905634213599648755143172546588641884780) (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-41707539364839639084584206440811322336229558657289165205151150838500457175830530550894239236841905634213599648755143172546588641884780 : Int) * (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 : Int) = (-83415078729679278169168412881622644672459117314578330410302301677000914351661061101788478473683811268427199297510286345093177283769560 : Int) * 1 * 5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) = N3.frac (-83415078729679278169168412881622644672459117314578330410302301677000914351661061101788478473683811268427199297510286345093177283769560) (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25266553369405394375722719332347681790882458334826616341233830335270870033327613119262096070753096897713484472128703803080929940443826476222561934423930301666187 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18014621285 : Int) * (1168158136865825680860288788626606414523829058187496177447283596668966216771552763717711760166701097216145026922656494140625 : Int) * (25266553369405394375722719332347681790882458334826616341233830335270870033327613119262096070753096897713484472128703803080929940443826476222561934423930301666187 : Int) = (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125 : Int) * 2181008634267 * 11584802083049549367143169984956811227781223784467159331190936859832206373444560154617158892673285709408941839024611734783879176177773322919865367761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) = N3.frac (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125) (25266553369405394375722719332347681790882458334826616341233830335270870033327613119262096070753096897713484472128703803080929940443826476222561934423930301666187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2181008634267 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-18014621285 : Int) * (-18014621285 : Int) * (4756798662747204566627289 : Int) = (324526580041975051225 : Int) * 2181008634267 * 2181008634267 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) = N3.frac (324526580041975051225) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082E0LogY ^ 2) = (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogY) := pow_two q11EdgeS005G012082E0LogY
  have hBridge39 : (q11EdgeS005G012082E0LogY ^ 2) = N3.frac (324526580041975051225) (4756798662747204566627289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4756798662747204566627289 - (324526580041975051225 : Int) * 1) * (4756798662747204566627289 : Int) = (4756474136167162591576064 : Int) * 1 * 4756798662747204566627289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2)) = N3.frac (4756474136167162591576064) (4756798662747204566627289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25266553369405394375722719332347681790882458334826616341233830335270870033327613119262096070753096897713484472128703803080929940443826476222561934423930301666187 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4756798662747204566627289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (25264829590718136336203179432941323671373066576836593199964515900856087561799612536603221493777431433391934883899322530249600753104251466235893461340592917184512 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4756474136167162591576064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125 : Int) * 4756798662747204566627289 * (25264829590718136336203179432941323671373066576836593199964515900856087561799612536603221493777431433391934883899322530249600753104251466235893461340592917184512 : Int) = (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125 : Int) * 25266553369405394375722719332347681790882458334826616341233830335270870033327613119262096070753096897713484472128703803080929940443826476222561934423930301666187 * (4756474136167162591576064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))) = N3.frac (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125) (25264829590718136336203179432941323671373066576836593199964515900856087561799612536603221493777431433391934883899322530249600753104251466235893461340592917184512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (25264829590718136336203179432941323671373066576836593199964515900856087561799612536603221493777431433391934883899322530249600753104251466235893461340592917184512 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125 : Int) * (12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256 : Int) = (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125 : Int) * 1 * 25264829590718136336203179432941323671373066576836593199964515900856087561799612536603221493777431433391934883899322530249600753104251466235893461340592917184512 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2)))) = N3.frac (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125) (12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G012082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G012082E0LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((270374251623 : Int) * 1099511627776 - (1081497006491 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082E0LogUp - q11EdgeS005G012082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1081497006491 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1081497006491 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1081497006491 : Int) = (1 : Int) * 1099511627776 * (1081497006491 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082E0LogUp - q11EdgeS005G012082E0LogDown) / q11EdgeS005G012082E0LogDown) = N3.frac (1) (1081497006491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-83415078729679278169168412881622644672459117314578330410302301677000914351661061101788478473683811268427199297510286345093177283769560 : Int) * 12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256 - (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125 : Int) * 5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111) * (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) = (-1460804310366792515310257452816914497843209782514057932474755234938894545599122498031469698638700903114106344129359155841080194026722032781706979169789921638195 : Int) * 5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 * 12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) = N3.frac (-1460804310366792515310257452816914497843209782514057932474755234938894545599122498031469698638700903114106344129359155841080194026722032781706979169789921638195) (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1460804310366792515310257452816914497843209782514057932474755234938894545599122498031469698638700903114106344129359155841080194026722032781706979169789921638195 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792) * (42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 : Int) = (28530146876860305633840550295178717276614307359167436777075982546363623316417084742229164352923898433711517166396480328886490511576704319674073121037137557243627125687351607857 : Int) * 88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) + ((q11EdgeS005G012082E0LogK : Rat) * L2.lo)) = N3.frac (28530146876860305633840550295178717276614307359167436777075982546363623316417084742229164352923898433711517166396480328886490511576704319674073121037137557243627125687351607857) (42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-83415078729679278169168412881622644672459117314578330410302301677000914351661061101788478473683811268427199297510286345093177283769560 : Int) * 12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256 + (21043926436629046499525375522839729832398504091325972159097972045984113907598738399769666006193868734142820447647785728089180908203125 : Int) * 5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111) * (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) = (-1460804310366792515310257158201944385036558789158800612718537581359837267035512270659861054861106196731768747354035069126917916027235765712706785921257206794445 : Int) * 5049367030587296183943129547031405727488154589777709680055043420685341058411639787057251251969952375476538469505885301676349882454749111 * 12632414795359068168101589716470661835686533288418296599982257950428043780899806268301610746888715716695967441949661265124800376552125733117946730670296458592256 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) = N3.frac (-1460804310366792515310257158201944385036558789158800612718537581359837267035512270659861054861106196731768747354035069126917916027235765712706785921257206794445) (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1081497006491 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1460804310366792515310257158201944385036558789158800612718537581359837267035512270659861054861106196731768747354035069126917916027235765712706785921257206794445 : Int) * 1081497006491 + (1 : Int) * 88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792) * (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) = (-1460804310285029086436402621058964490112937054747538209812728486246056119913104274618495853132752118255846311480741624170436411553943507759402399726078804707533 : Int) * 88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 * 1081497006491 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) + ((q11EdgeS005G012082E0LogUp - q11EdgeS005G012082E0LogDown) / q11EdgeS005G012082E0LogDown)) = N3.frac (-1460804310285029086436402621058964490112937054747538209812728486246056119913104274618495853132752118255846311480741624170436411553943507759402399726078804707533) (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1460804310285029086436402621058964490112937054747538209812728486246056119913104274618495853132752118255846311480741624170436411553943507759402399726078804707533 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792) * (42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 : Int) = (28530146876899293474951867803554582967278114205682050098147527423278490003183658662033723179357198179622338751039290455042112781477229486127519596104074048762833948614202916303 : Int) * 88426903567513477176711128015294632849805733018928076199875805652996306466298643878111275228221010016871772093647628855873602635864880131825627114692075210145792 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) + ((q11EdgeS005G012082E0LogUp - q11EdgeS005G012082E0LogDown) / q11EdgeS005G012082E0LogDown)) + ((q11EdgeS005G012082E0LogK : Rat) * L2.hi)) = N3.frac (28530146876899293474951867803554582967278114205682050098147527423278490003183658662033723179357198179622338751039290455042112781477229486127519596104074048762833948614202916303) (42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (743959553866 : Int) * 42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 ≤ (28530146876860305633840550295178717276614307359167436777075982546363623316417084742229164352923898433711517166396480328886490511576704319674073121037137557243627125687351607857 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (28530146876860305633840550295178717276614307359167436777075982546363623316417084742229164352923898433711517166396480328886490511576704319674073121037137557243627125687351607857 : Int) * 1099511627776 < ((743959553866 : Int)+1) * 42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) + ((q11EdgeS005G012082E0LogK : Rat) * L2.lo))) = N3.frac (743959553866) 1099511627776 := root129_rdn_cert (743959553866 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((743959553868 : Int)-1) * 42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 < (28530146876899293474951867803554582967278114205682050098147527423278490003183658662033723179357198179622338751039290455042112781477229486127519596104074048762833948614202916303 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (28530146876899293474951867803554582967278114205682050098147527423278490003183658662033723179357198179622338751039290455042112781477229486127519596104074048762833948614202916303 : Int) * 1099511627776 ≤ (743959553868 : Int) * 42165233405834902370791973121306721138861528882469213581025984598634865983151742877059590925322060593067060515235723903595734899456443849480451161714589696000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) + ((q11EdgeS005G012082E0LogUp - q11EdgeS005G012082E0LogDown) / q11EdgeS005G012082E0LogDown)) + ((q11EdgeS005G012082E0LogK : Rat) * L2.hi))) = N3.frac (743959553868) 1099511627776 := root129_rup_cert (743959553868 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082E0LogPositive.lo = N3.frac (371979776933) (549755813888) := by simp only [q11EdgeS005G012082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082E0LogPositive.hi = N3.frac (185989888467) (274877906944) := by simp only [q11EdgeS005G012082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (743959553866 : Int) * 549755813888 = (371979776933 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) + ((q11EdgeS005G012082E0LogK : Rat) * L2.lo))) = q11EdgeS005G012082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (743959553868 : Int) * 274877906944 = (185989888467 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082E0LogY * q11EdgeS005G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082E0LogY) * q11EdgeS005G012082E0LogP6) / ((1 : Rat) - (q11EdgeS005G012082E0LogY ^ 2))))) + ((q11EdgeS005G012082E0LogUp - q11EdgeS005G012082E0LogDown) / q11EdgeS005G012082E0LogDown)) + ((q11EdgeS005G012082E0LogK : Rat) * L2.hi))) = q11EdgeS005G012082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082E0LogValue : QI := ⟨((371979776933 : Rat) / 549755813888), ((185989888467 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082E0LogValue_exact : logI q11EdgeS005G012082E0LogArgument = q11EdgeS005G012082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082E0LogArgument q11EdgeS005G012082E0LogK q11EdgeS005G012082E0LogPositive q11EdgeS005G012082E0LogValue q11EdgeS005G012082E0LogK_exact q11EdgeS005G012082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E0LogArgument = N3.frac (1260161070693826530512053584454825675012721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (1260161070693826530512053584454825675012721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082E0LogPositive.lo = N3.frac (371979776933) (549755813888) := by simp only [q11EdgeS005G012082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082E0LogPositive.hi = N3.frac (185989888467) (274877906944) := by simp only [q11EdgeS005G012082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082E0LogValue.lo = N3.frac (371979776933) (549755813888) := by simp only [q11EdgeS005G012082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082E0LogValue.hi = N3.frac (185989888467) (274877906944) := by simp only [q11EdgeS005G012082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (371979776933 : Int) * 549755813888 = (371979776933 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082E0LogPositive.lo = q11EdgeS005G012082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (185989888467 : Int) * 274877906944 = (185989888467 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082E0LogPositive.hi = q11EdgeS005G012082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082E0AtanMagnitude : Rat := ((678723453294863809561 : Rat) / 894145147412500000000)
def q11EdgeS005G012082E0AtanReduced : Rat := ((678723453294863809561 : Rat) / 894145147412500000000)
def q11EdgeS005G012082E0AtanRatio : Rat := ((32458370941955238244 : Rat) / 5612750949534591428683)
def q11EdgeS005G012082E0AtanDown : Rat := ((794805359 : Rat) / 137438953472)
def q11EdgeS005G012082E0AtanUp : Rat := ((6358442873 : Rat) / 1099511627776)
def q11EdgeS005G012082E0AtanIndex : Nat := 3
theorem q11EdgeS005G012082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082E0AtanArgument = q11EdgeS005G012082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082E0AtanArgument = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (678723453294863809561 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082E0AtanMagnitude = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (678723453294863809561 : Int) * 894145147412500000000 = (678723453294863809561 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082E0AtanArgument = q11EdgeS005G012082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082E0AtanMagnitude = q11EdgeS005G012082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G012082E0AtanMagnitude = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (678723453294863809561 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082E0AtanReduced = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (678723453294863809561 : Int) * 894145147412500000000 = (678723453294863809561 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082E0AtanMagnitude = q11EdgeS005G012082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082E0AtanIndex_exact : atIdx q11EdgeS005G012082E0AtanReduced = q11EdgeS005G012082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G012082E0AtanReduced = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 894145147412500000000 ≤ (678723453294863809561 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 894145147412500000000 ≤ (678723453294863809561 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 894145147412500000000 ≤ (678723453294863809561 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G012082E0AtanIndex]
theorem q11EdgeS005G012082E0AtanRatio_exact : (q11EdgeS005G012082E0AtanReduced - (q11EdgeS005G012082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082E0AtanReduced * ((q11EdgeS005G012082E0AtanIndex : Rat) / 4)) = q11EdgeS005G012082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G012082E0AtanReduced = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G012082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G012082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G012082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((678723453294863809561 : Int) * 4 - (3 : Int) * 894145147412500000000) * (894145147412500000000 : Int) = (8114592735488809561 : Int) * 894145147412500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082E0AtanReduced - ((q11EdgeS005G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (8114592735488809561) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (678723453294863809561 : Int) * (3 : Int) * (3576580589650000000000 : Int) = (2036170359884591428683 : Int) * 894145147412500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082E0AtanReduced * ((q11EdgeS005G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2036170359884591428683) (3576580589650000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3576580589650000000000 + (2036170359884591428683 : Int) * 1) * (3576580589650000000000 : Int) = (5612750949534591428683 : Int) * 1 * 3576580589650000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082E0AtanReduced * ((q11EdgeS005G012082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5612750949534591428683) (3576580589650000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5612750949534591428683 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5612750949534591428683 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (8114592735488809561 : Int) * 3576580589650000000000 * (5612750949534591428683 : Int) = (32458370941955238244 : Int) * 894145147412500000000 * (5612750949534591428683 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082E0AtanReduced - ((q11EdgeS005G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082E0AtanReduced * ((q11EdgeS005G012082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32458370941955238244) (5612750949534591428683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082E0AtanRatio = N3.frac (32458370941955238244) (5612750949534591428683) := by simp only [q11EdgeS005G012082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5612750949534591428683 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5612750949534591428683 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (32458370941955238244 : Int) * 5612750949534591428683 = (32458370941955238244 : Int) * 5612750949534591428683 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082E0AtanReduced - ((q11EdgeS005G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082E0AtanReduced * ((q11EdgeS005G012082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082E0AtanDown_exact : rdn q11EdgeS005G012082E0AtanRatio = q11EdgeS005G012082E0AtanDown := by
  have hBridge1 : q11EdgeS005G012082E0AtanRatio = N3.frac (32458370941955238244) (5612750949534591428683) := by simp only [q11EdgeS005G012082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5612750949534591428683 : Nat) := by decide +kernel
  have hInt3 : (6358442872 : Int) * 5612750949534591428683 ≤ (32458370941955238244 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (32458370941955238244 : Int) * 1099511627776 < ((6358442872 : Int)+1) * 5612750949534591428683 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082E0AtanRatio) = N3.frac (6358442872) 1099511627776 := root129_rdn_cert (6358442872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6358442872 : Int) * 137438953472 = (794805359 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082E0AtanRatio) = q11EdgeS005G012082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082E0AtanUp_exact : rup q11EdgeS005G012082E0AtanRatio = q11EdgeS005G012082E0AtanUp := by
  have hBridge1 : q11EdgeS005G012082E0AtanRatio = N3.frac (32458370941955238244) (5612750949534591428683) := by simp only [q11EdgeS005G012082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5612750949534591428683 : Nat) := by decide +kernel
  have hInt3 : ((6358442873 : Int)-1) * 5612750949534591428683 < (32458370941955238244 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (32458370941955238244 : Int) * 1099511627776 ≤ (6358442873 : Int) * 5612750949534591428683 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082E0AtanRatio) = N3.frac (6358442873) 1099511627776 := root129_rup_cert (6358442873 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082E0AtanUp = N3.frac (6358442873) (1099511627776) := by simp only [q11EdgeS005G012082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6358442873 : Int) * 1099511627776 = (6358442873 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082E0AtanRatio) = q11EdgeS005G012082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082E0AtanH0 : Rat := ((8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G012082E0AtanH1 : Rat := ((147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G012082E0AtanH2 : Rat := ((4670699188182461393134075078655155192772859128102359729997025879104677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G012082E0AtanH3 : Rat := ((35323461596360198080080623306099255027229178879 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G012082E0AtanH4 : Rat := ((207778439806236133332695 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G012082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082E0AtanP1 : Rat := ((631715558695118881 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G012082E0AtanP2 : Rat := ((399064547097486188057691454722692161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G012082E0AtanP3 : Rat := ((252095283325103069111333890467595261198440778261791841 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G012082E0AtanP4 : Rat := ((159252512750121771961502457351383899705340149694764975647268147570849921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G012082E0AtanP5 : Rat := ((100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G012082E0AtanP6 : Rat := ((63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G012082E0AtanH6_exact : hsum (-q11EdgeS005G012082E0AtanDown ^ 2) 6 0 = q11EdgeS005G012082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge8 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (-631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082E0AtanH5_exact : hsum (-q11EdgeS005G012082E0AtanDown ^ 2) 5 1 = q11EdgeS005G012082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge8 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (-631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-631715558695118881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH6)) = q11EdgeS005G012082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E0AtanDown ^ 2) 5 0 q11EdgeS005G012082E0AtanH6 q11EdgeS005G012082E0AtanH5 q11EdgeS005G012082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_95c3c914748cc7da : q11EdgeS005G012082E0AtanH4 = N3.frac (207778439806236133332695) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanH4_exact : hsum (-q11EdgeS005G012082E0AtanDown ^ 2) 4 2 = q11EdgeS005G012082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge8 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (-631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E0AtanH4 = N3.frac (207778439806236133332695) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_95c3c914748cc7da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-631715558695118881 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-631715558695118881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH5) = N3.frac (-631715558695118881) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-631715558695118881 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207778439806236133332695 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH5)) = N3.frac (207778439806236133332695) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207778439806236133332695 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207778439806236133332695 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH5)) = q11EdgeS005G012082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E0AtanDown ^ 2) 4 1 q11EdgeS005G012082E0AtanH5 q11EdgeS005G012082E0AtanH4 q11EdgeS005G012082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a259c440e3598231 : q11EdgeS005G012082E0AtanH3 = N3.frac (35323461596360198080080623306099255027229178879) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanH3_exact : hsum (-q11EdgeS005G012082E0AtanDown ^ 2) 3 3 = q11EdgeS005G012082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge8 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (-631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E0AtanH3 = N3.frac (35323461596360198080080623306099255027229178879) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a259c440e3598231
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E0AtanH4 = N3.frac (207778439806236133332695) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_95c3c914748cc7da
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-631715558695118881 : Int) * (207778439806236133332695 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-131256873186996587422062539392799749114295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH4) = N3.frac (-131256873186996587422062539392799749114295) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-131256873186996587422062539392799749114295 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35323461596360198080080623306099255027229178879 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH4)) = N3.frac (35323461596360198080080623306099255027229178879) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35323461596360198080080623306099255027229178879 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35323461596360198080080623306099255027229178879 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH4)) = q11EdgeS005G012082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E0AtanDown ^ 2) 3 2 q11EdgeS005G012082E0AtanH4 q11EdgeS005G012082E0AtanH3 q11EdgeS005G012082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_76dec07b743e9d0a : q11EdgeS005G012082E0AtanH2 = N3.frac (4670699188182461393134075078655155192772859128102359729997025879104677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanH2_exact : hsum (-q11EdgeS005G012082E0AtanDown ^ 2) 2 4 = q11EdgeS005G012082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge8 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (-631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E0AtanH2 = N3.frac (4670699188182461393134075078655155192772859128102359729997025879104677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_76dec07b743e9d0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E0AtanH3 = N3.frac (35323461596360198080080623306099255027229178879) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a259c440e3598231
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-631715558695118881 : Int) * (35323461596360198080080623306099255027229178879 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-22314380277390258397057034199164286955228620558890470834919314399 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH3) = N3.frac (-22314380277390258397057034199164286955228620558890470834919314399) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-22314380277390258397057034199164286955228620558890470834919314399 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670699188182461393134075078655155192772859128102359729997025879104677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH3)) = N3.frac (4670699188182461393134075078655155192772859128102359729997025879104677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670699188182461393134075078655155192772859128102359729997025879104677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670699188182461393134075078655155192772859128102359729997025879104677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH3)) = q11EdgeS005G012082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E0AtanDown ^ 2) 2 3 q11EdgeS005G012082E0AtanH3 q11EdgeS005G012082E0AtanH2 q11EdgeS005G012082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9e12d9c59f3f40ca : q11EdgeS005G012082E0AtanH1 = N3.frac (147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanH1_exact : hsum (-q11EdgeS005G012082E0AtanDown ^ 2) 1 5 = q11EdgeS005G012082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge8 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (-631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E0AtanH1 = N3.frac (147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9e12d9c59f3f40ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E0AtanH2 = N3.frac (4670699188182461393134075078655155192772859128102359729997025879104677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_76dec07b743e9d0a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-631715558695118881 : Int) * (4670699188182461393134075078655155192772859128102359729997025879104677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-2950553347159521797954150594547594603823862733846184782248948490534046333876050358106437 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH2) = N3.frac (-2950553347159521797954150594547594603823862733846184782248948490534046333876050358106437) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-2950553347159521797954150594547594603823862733846184782248948490534046333876050358106437 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH2)) = N3.frac (147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH2)) = q11EdgeS005G012082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E0AtanDown ^ 2) 1 4 q11EdgeS005G012082E0AtanH2 q11EdgeS005G012082E0AtanH1 q11EdgeS005G012082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_83ebf0231c5a4b78 : q11EdgeS005G012082E0AtanH0 = N3.frac (8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanH0_exact : hsum (-q11EdgeS005G012082E0AtanDown ^ 2) 0 6 = q11EdgeS005G012082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge8 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (-631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082E0AtanH0 = N3.frac (8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_83ebf0231c5a4b78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082E0AtanH1 = N3.frac (147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9e12d9c59f3f40ca
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-631715558695118881 : Int) * (147045583988298554830705468981457438406299050805025926908014139739278866030331992427255891643 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-92890983242818048833410309399110207395056739928280322168115138445575102119703576623389016632579871093539411483 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH1) = N3.frac (-92890983242818048833410309399110207395056739928280322168115138445575102119703576623389016632579871093539411483) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-92890983242818048833410309399110207395056739928280322168115138445575102119703576623389016632579871093539411483 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH1)) = N3.frac (8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082E0AtanDown ^ 2)) * q11EdgeS005G012082E0AtanH1)) = q11EdgeS005G012082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082E0AtanDown ^ 2) 0 5 q11EdgeS005G012082E0AtanH1 q11EdgeS005G012082E0AtanH0 q11EdgeS005G012082E0AtanH1_exact hBridge33
theorem q11EdgeS005G012082E0AtanP0_exact : (q11EdgeS005G012082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G012082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85a4e68abaaa6062 : q11EdgeS005G012082E0AtanP1 = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanP1_exact : (q11EdgeS005G012082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G012082E0AtanP1 = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_85a4e68abaaa6062
  have hBridge2 : q11EdgeS005G012082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge10 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (631715558695118881 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E0AtanP0 * (q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (631715558695118881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (631715558695118881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E0AtanP0 * (q11EdgeS005G012082E0AtanDown ^ 2)) = q11EdgeS005G012082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0AtanDown ^ 2) 0 q11EdgeS005G012082E0AtanP0 q11EdgeS005G012082E0AtanP1 q11EdgeS005G012082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2f53d94ae4159f6 : q11EdgeS005G012082E0AtanP2 = N3.frac (399064547097486188057691454722692161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanP2_exact : (q11EdgeS005G012082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G012082E0AtanP2 = N3.frac (399064547097486188057691454722692161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e2f53d94ae4159f6
  have hBridge2 : q11EdgeS005G012082E0AtanP1 = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_85a4e68abaaa6062
  have hBridge3 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge10 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (631715558695118881 : Int) * (631715558695118881 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (399064547097486188057691454722692161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E0AtanP1 * (q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (399064547097486188057691454722692161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (399064547097486188057691454722692161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (399064547097486188057691454722692161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E0AtanP1 * (q11EdgeS005G012082E0AtanDown ^ 2)) = q11EdgeS005G012082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0AtanDown ^ 2) 1 q11EdgeS005G012082E0AtanP1 q11EdgeS005G012082E0AtanP2 q11EdgeS005G012082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e835c64fb920ca1f : q11EdgeS005G012082E0AtanP3 = N3.frac (252095283325103069111333890467595261198440778261791841) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanP3_exact : (q11EdgeS005G012082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G012082E0AtanP3 = N3.frac (252095283325103069111333890467595261198440778261791841) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e835c64fb920ca1f
  have hBridge2 : q11EdgeS005G012082E0AtanP2 = N3.frac (399064547097486188057691454722692161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e2f53d94ae4159f6
  have hBridge3 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge10 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (399064547097486188057691454722692161 : Int) * (631715558695118881 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (252095283325103069111333890467595261198440778261791841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E0AtanP2 * (q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (252095283325103069111333890467595261198440778261791841) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252095283325103069111333890467595261198440778261791841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (252095283325103069111333890467595261198440778261791841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E0AtanP2 * (q11EdgeS005G012082E0AtanDown ^ 2)) = q11EdgeS005G012082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0AtanDown ^ 2) 2 q11EdgeS005G012082E0AtanP2 q11EdgeS005G012082E0AtanP3 q11EdgeS005G012082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a9c2f7ba7e01b2d : q11EdgeS005G012082E0AtanP4 = N3.frac (159252512750121771961502457351383899705340149694764975647268147570849921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanP4_exact : (q11EdgeS005G012082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G012082E0AtanP4 = N3.frac (159252512750121771961502457351383899705340149694764975647268147570849921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4a9c2f7ba7e01b2d
  have hBridge2 : q11EdgeS005G012082E0AtanP3 = N3.frac (252095283325103069111333890467595261198440778261791841) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e835c64fb920ca1f
  have hBridge3 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge10 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252095283325103069111333890467595261198440778261791841 : Int) * (631715558695118881 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (159252512750121771961502457351383899705340149694764975647268147570849921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E0AtanP3 * (q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (159252512750121771961502457351383899705340149694764975647268147570849921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159252512750121771961502457351383899705340149694764975647268147570849921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (159252512750121771961502457351383899705340149694764975647268147570849921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E0AtanP3 * (q11EdgeS005G012082E0AtanDown ^ 2)) = q11EdgeS005G012082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0AtanDown ^ 2) 3 q11EdgeS005G012082E0AtanP3 q11EdgeS005G012082E0AtanP4 q11EdgeS005G012082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_429a7320ece32066 : q11EdgeS005G012082E0AtanP5 = N3.frac (100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanP5_exact : (q11EdgeS005G012082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G012082E0AtanP5 = N3.frac (100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_429a7320ece32066
  have hBridge2 : q11EdgeS005G012082E0AtanP4 = N3.frac (159252512750121771961502457351383899705340149694764975647268147570849921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4a9c2f7ba7e01b2d
  have hBridge3 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge10 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159252512750121771961502457351383899705340149694764975647268147570849921 : Int) * (631715558695118881 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E0AtanP4 * (q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E0AtanP4 * (q11EdgeS005G012082E0AtanDown ^ 2)) = q11EdgeS005G012082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0AtanDown ^ 2) 4 q11EdgeS005G012082E0AtanP4 q11EdgeS005G012082E0AtanP5 q11EdgeS005G012082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4f902543e862f2d7 : q11EdgeS005G012082E0AtanP6 = N3.frac (63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanP6_exact : (q11EdgeS005G012082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G012082E0AtanP6 = N3.frac (63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4f902543e862f2d7
  have hBridge2 : q11EdgeS005G012082E0AtanP5 = N3.frac (100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_429a7320ece32066
  have hBridge3 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (794805359 : Int) * (794805359 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (631715558695118881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082E0AtanDown ^ 2) = (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanDown) := pow_two q11EdgeS005G012082E0AtanDown
  have hBridge10 : (q11EdgeS005G012082E0AtanDown ^ 2) = N3.frac (631715558695118881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100602290065544718201912158103717445507419188408824260850067930448267087825162983304458401 : Int) * (631715558695118881 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082E0AtanP5 * (q11EdgeS005G012082E0AtanDown ^ 2)) = N3.frac (63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082E0AtanP5 * (q11EdgeS005G012082E0AtanDown ^ 2)) = q11EdgeS005G012082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082E0AtanDown ^ 2) 5 q11EdgeS005G012082E0AtanP5 q11EdgeS005G012082E0AtanP6 q11EdgeS005G012082E0AtanP5_exact hBridge19
def q11EdgeS005G012082E0AtanSeries : QI := ⟨((1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521 : Rat) / (45045 * 2 ^ 481)), ((1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G012082E0AtanShifted : QI := ⟨((17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G012082E0AtanPositive : QI := ⟨((17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G012082E0AtanValue : QI := ⟨((713895323597 : Rat) / 1099511627776), ((713895323599 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_038c61d310349144 : q11EdgeS005G012082E0AtanSeries.lo = N3.frac (1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_357c07e8f1dd4005 : q11EdgeS005G012082E0AtanSeries.hi = N3.frac (1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanSeries_exact : atser q11EdgeS005G012082E0AtanRatio = q11EdgeS005G012082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082E0AtanRatio q11EdgeS005G012082E0AtanDown q11EdgeS005G012082E0AtanUp q11EdgeS005G012082E0AtanH0 q11EdgeS005G012082E0AtanP6 q11EdgeS005G012082E0AtanSeries
    q11EdgeS005G012082E0AtanDown_exact q11EdgeS005G012082E0AtanUp_exact q11EdgeS005G012082E0AtanH0_exact q11EdgeS005G012082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E0AtanDown = N3.frac (794805359) (137438953472) := by simp only [q11EdgeS005G012082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082E0AtanUp = N3.frac (6358442873) (1099511627776) := by simp only [q11EdgeS005G012082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082E0AtanH0 = N3.frac (8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_83ebf0231c5a4b78
  have hBridge7 : q11EdgeS005G012082E0AtanP6 = N3.frac (63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4f902543e862f2d7
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (794805359 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (794805359 : Int) * (8332911959511561287819506063994654956845906735994615952126613418413277199448529391183534849092268341478696865032677 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (6623043081494979934015884844395948707057040410982718953897119791476181994874203004781680850621791163273310252664471389716043 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanH0) = N3.frac (6623043081494979934015884844395948707057040410982718953897119791476181994874203004781680850621791163273310252664471389716043) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (794805359 : Int) * (63552031874763989529272556795447599364405058406883253511508307748783562105693086917276639272719564014169281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (50511495509401235738085715512653618778514134268498812378302371171754400892714189891104262579467371982605296471976879 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanP6) = N3.frac (50511495509401235738085715512653618778514134268498812378302371171754400892714189891104262579467371982605296471976879) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (50511495509401235738085715512653618778514134268498812378302371171754400892714189891104262579467371982605296471976879 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (50511495509401235738085715512653618778514134268498812378302371171754400892714189891104262579467371982605296471976879 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanP6) / (13 : Rat)) = N3.frac (50511495509401235738085715512653618778514134268498812378302371171754400892714189891104262579467371982605296471976879) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((6623043081494979934015884844395948707057040410982718953897119791476181994874203004781680850621791163273310252664471389716043 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (50511495509401235738085715512653618778514134268498812378302371171754400892714189891104262579467371982605296471976879 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanH0) - ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanP6) / (13 : Rat))) = N3.frac (1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((6623043081494979934015884844395948707057040410982718953897119791476181994874203004781680850621791163273310252664471389716043 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (50511495509401235738085715512653618778514134268498812378302371171754400892714189891104262579467371982605296471976879 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1626374706457986441194352525631038204959628926889604721241517064688359391523466845867323195827218570366612543370171436475738996590022392473115181991 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanH0) + ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanP6) / (13 : Rat))) = N3.frac (1626374706457986441194352525631038204959628926889604721241517064688359391523466845867323195827218570366612543370171436475738996590022392473115181991) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((6358442873 : Int) * 137438953472 - (794805359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082E0AtanUp - q11EdgeS005G012082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1626374706457986441194352525631038204959628926889604721241517064688359391523466845867323195827218570366612543370171436475738996590022392473115181991 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanH0) + ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G012082E0AtanUp - q11EdgeS005G012082E0AtanDown)) = N3.frac (1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082E0AtanSeries.lo = N3.frac (1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_038c61d310349144
  have hBridge52 : q11EdgeS005G012082E0AtanSeries.hi = N3.frac (1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_357c07e8f1dd4005
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanH0) - ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanP6) / (13 : Rat))) = q11EdgeS005G012082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanH0) + ((q11EdgeS005G012082E0AtanDown * q11EdgeS005G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G012082E0AtanUp - q11EdgeS005G012082E0AtanDown)) = q11EdgeS005G012082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5d27ea36d4adcd7b : q11EdgeS005G012082E0AtanShifted.lo = N3.frac (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26503309b1661f9c : q11EdgeS005G012082E0AtanShifted.hi = N3.frac (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanShifted_exact : atanS q11EdgeS005G012082E0AtanReduced = q11EdgeS005G012082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082E0AtanReduced q11EdgeS005G012082E0AtanRatio q11EdgeS005G012082E0AtanIndex q11EdgeS005G012082E0AtanSeries q11EdgeS005G012082E0AtanShifted
    q11EdgeS005G012082E0AtanIndex_exact q11EdgeS005G012082E0AtanRatio_exact q11EdgeS005G012082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082E0AtanSeries.lo = N3.frac (1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_038c61d310349144
  have hBridge9 : q11EdgeS005G012082E0AtanSeries.hi = N3.frac (1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_357c07e8f1dd4005
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1626374706457986441194352525280993541079478363224670712738827486553256441042770076085687763606960572180103207424818896800030108750567687922315410521 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G012082E0AtanSeries.lo) = N3.frac (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1626374706713771209443536997387243602821466147592415464149018955511638501071059789094417019704001975674436604391144466051944152722960409116560081831 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G012082E0AtanSeries.hi) = N3.frac (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082E0AtanShifted.lo = N3.frac (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5d27ea36d4adcd7b
  have hBridge21 : q11EdgeS005G012082E0AtanShifted.hi = N3.frac (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26503309b1661f9c
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G012082E0AtanSeries.lo) = q11EdgeS005G012082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G012082E0AtanSeries.hi) = q11EdgeS005G012082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_483d7ccba0ec9d17 : q11EdgeS005G012082E0AtanPositive.lo = N3.frac (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a6240e71847fda2 : q11EdgeS005G012082E0AtanPositive.hi = N3.frac (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082E0AtanPositive_exact : atanP q11EdgeS005G012082E0AtanMagnitude = q11EdgeS005G012082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082E0AtanMagnitude q11EdgeS005G012082E0AtanReduced q11EdgeS005G012082E0AtanShifted q11EdgeS005G012082E0AtanPositive
    q11EdgeS005G012082E0AtanReduced_exact q11EdgeS005G012082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E0AtanMagnitude = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (678723453294863809561 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082E0AtanShifted.lo = N3.frac (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5d27ea36d4adcd7b
  have hBridge10 : q11EdgeS005G012082E0AtanShifted.hi = N3.frac (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26503309b1661f9c
  have hBridge11 : q11EdgeS005G012082E0AtanPositive.lo = N3.frac (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_483d7ccba0ec9d17
  have hBridge12 : q11EdgeS005G012082E0AtanPositive.hi = N3.frac (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a6240e71847fda2
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082E0AtanShifted.lo = q11EdgeS005G012082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082E0AtanShifted.hi = q11EdgeS005G012082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082E0AtanValue_exact : atanI q11EdgeS005G012082E0AtanArgument = q11EdgeS005G012082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082E0AtanArgument q11EdgeS005G012082E0AtanMagnitude q11EdgeS005G012082E0AtanPositive q11EdgeS005G012082E0AtanValue
    q11EdgeS005G012082E0AtanMagnitude_exact q11EdgeS005G012082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E0AtanArgument = N3.frac (678723453294863809561) (894145147412500000000) := by simp only [q11EdgeS005G012082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (678723453294863809561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082E0AtanPositive.lo = N3.frac (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_483d7ccba0ec9d17
  have hBridge10 : q11EdgeS005G012082E0AtanPositive.hi = N3.frac (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a6240e71847fda2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (713895323597 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3481719299331286563455766916751888787500949650627591631967474907277951353231902373799920266595563208386958714275945893868935606774799534753484770298711803028307968 rfl
  have hInt13 : (17414431562468376527640422966359709225973330497103654853005176003769682895871078239249608798402623576613881868659153763529714592280206606664112672281833086135792393 : Int) * 1099511627776 < ((713895323597 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23339257615834399102167716210085493766066098104870078635223596650019730450497410972742283333810129052525822831813943885856225767216888394709299229701288196971692031 rfl
  have hBridge14 : (rdn q11EdgeS005G012082E0AtanPositive.lo) = N3.frac (713895323597) 1099511627776 := root129_rdn_cert (713895323597 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((713895323599 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3481719328821262586696952370979990510772974702918942533028816736057632895464787243188558402180664814974427730347896308688529914402779915868038276316148508080996351 rfl
  have hInt17 : (17414431562492770064067961151384372941513945185862486936125053120510011618921118595265899367331085994999480220499298451271347325834772059607046286959161871233223927 : Int) * 1099511627776 ≤ (713895323599 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23339257586344423078926530755857392042794073052578727734162254821240048908264526103353645198225027445938353815741993471036631459588908013594745723683851491919003648 rfl
  have hBridge18 : (rup q11EdgeS005G012082E0AtanPositive.hi) = N3.frac (713895323599) 1099511627776 := root129_rup_cert (713895323599 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082E0AtanValue.lo = N3.frac (713895323597) (1099511627776) := by simp only [q11EdgeS005G012082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082E0AtanValue.hi = N3.frac (713895323599) (1099511627776) := by simp only [q11EdgeS005G012082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (713895323597 : Int) * 1099511627776 = (713895323597 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082E0AtanPositive.lo) = q11EdgeS005G012082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (713895323599 : Int) * 1099511627776 = (713895323599 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082E0AtanPositive.hi) = q11EdgeS005G012082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082E0 : EV := ⟨⟨((180585161153 : Rat) / 1099511627776), ((180585161157 : Rat) / 1099511627776)⟩, ⟨((371979776933 : Rat) / 1099511627776), ((185989888467 : Rat) / 549755813888)⟩, ⟨((713895323597 : Rat) / 1099511627776), ((713895323599 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082E0AtU_exact : edge q11EdgeS005G012082E0U q11EdgeS005G012082Y = q11EdgeS005G012082E0 := by
  refine q11Edge082_exact q11EdgeS005G012082E0U q11EdgeS005G012082Y q11EdgeS005G012082E0LogArgument q11EdgeS005G012082E0AtanArgument q11EdgeS005G012082E0LogValue q11EdgeS005G012082E0AtanValue q11EdgeS005G012082E0
    q11EdgeS005G012082E0LogArgument_exact q11EdgeS005G012082E0AtanArgument_exact q11EdgeS005G012082E0LogValue_exact q11EdgeS005G012082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082E0U = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (800359831592118445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (678723453294863809561 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082E0LogValue.lo = N3.frac (371979776933) (549755813888) := by simp only [q11EdgeS005G012082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082E0LogValue.hi = N3.frac (185989888467) (274877906944) := by simp only [q11EdgeS005G012082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (371979776933 : Int) * (1099511627776 : Int) = (371979776933 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.lo) = N3.frac (371979776933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (185989888467 : Int) * (549755813888 : Int) = (185989888467 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.hi) = N3.frac (185989888467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082E0AtanValue.lo = N3.frac (713895323597) (1099511627776) := by simp only [q11EdgeS005G012082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082E0AtanValue.hi = N3.frac (713895323599) (1099511627776) := by simp only [q11EdgeS005G012082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((371979776933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727531850843 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.lo) - (1 : Rat)) = N3.frac (-727531850843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (678723453294863809561 : Int) * (-727531850843 : Int) * (880004941240375381154143928320000 : Int) = (-493792930186164733995532209309923 : Int) * 800359831592118445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.lo) - (1 : Rat))) = N3.frac (-493792930186164733995532209309923) (880004941240375381154143928320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (713895323597 : Int) * (5500030882752346132213399552 : Int) = (3989537745967087217142265625 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082E0AtanValue.lo) = N3.frac (3989537745967087217142265625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-493792930186164733995532209309923 : Int) * 5500030882752346132213399552 + (3989537745967087217142265625 : Int) * 880004941240375381154143928320000) * (880004941240375381154143928320000 : Int) = (144533109168569220747230290690077 : Int) * 880004941240375381154143928320000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E0AtanValue.lo)) = N3.frac (144533109168569220747230290690077) (880004941240375381154143928320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((185989888467 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-363765925421 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.hi) - (1 : Rat)) = N3.frac (-363765925421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (678723453294863809561 : Int) * (-363765925421 : Int) * (440002470620187690577071964160000 : Int) = (-246896465092743005271118672750181 : Int) * 800359831592118445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.hi) - (1 : Rat))) = N3.frac (-246896465092743005271118672750181) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (713895323599 : Int) * (5500030882752346132213399552 : Int) = (3989537745978264031484921875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082E0AtanValue.hi) = N3.frac (3989537745978264031484921875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-246896465092743005271118672750181 : Int) * 5500030882752346132213399552 + (3989537745978264031484921875 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (72266554585518117247675077249819 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E0AtanValue.hi)) = N3.frac (72266554585518117247675077249819) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (880004941240375381154143928320000 : Nat) := by decide +kernel
  have hInt79 : (180585161153 : Int) * 880004941240375381154143928320000 ≤ (144533109168569220747230290690077 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (144533109168569220747230290690077 : Int) * 1099511627776 < ((180585161153 : Int)+1) * 880004941240375381154143928320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E0AtanValue.lo))) = N3.frac (180585161153) 1099511627776 := root129_rdn_cert (180585161153 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt83 : ((180585161157 : Int)-1) * 440002470620187690577071964160000 < (72266554585518117247675077249819 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (72266554585518117247675077249819 : Int) * 1099511627776 ≤ (180585161157 : Int) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E0AtanValue.hi))) = N3.frac (180585161157) 1099511627776 := root129_rup_cert (180585161157 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082E0.g.lo = N3.frac (180585161153) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (180585161153 : Int) * 1099511627776 = (180585161153 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E0AtanValue.lo))) = q11EdgeS005G012082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082E0.g.hi = N3.frac (180585161157) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (180585161157 : Int) * 1099511627776 = (180585161157 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082E0AtanValue.hi))) = q11EdgeS005G012082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082E0.l.lo = N3.frac (371979776933) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (371979776933 : Int) * 1099511627776 = (371979776933 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.lo) = q11EdgeS005G012082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082E0.l.hi = N3.frac (185989888467) (549755813888) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (185989888467 : Int) * 549755813888 = (185989888467 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082E0LogValue.hi) = q11EdgeS005G012082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082E0.a.lo = N3.frac (713895323597) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (713895323597 : Int) * 1099511627776 = (713895323597 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082E0AtanValue.lo = q11EdgeS005G012082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082E0.a.hi = N3.frac (713895323599) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (713895323599 : Int) * 1099511627776 = (713895323599 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082E0AtanValue.hi = q11EdgeS005G012082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082E0_exact : edge (q11EdgeS005G012082X) q11EdgeS005G012082Y = q11EdgeS005G012082E0 := by
  rw [q11EdgeS005G012082E0U_exact]
  exact q11EdgeS005G012082E0AtU_exact

end Li2Lean.P0.Q11Data
end
