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

def q11EdgeS005G012082F00U : Rat := ((1078903369090923032061 : Rat) / 800359831592118445000)
def q11EdgeS005G012082F00LogArgument : Rat := ((1963528024477065847674039074777165633907721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082F00AtanArgument : Rat := ((1078903369090923032061 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082F00U_exact : q11EdgeS005G012082X + frequencyEdge 0 = q11EdgeS005G012082F00U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 2 + (1 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (1078903369090923032061 : Int) * 800359831592118445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X + frequencyEdge 0) = N3.frac (1078903369090923032061) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082F00U = N3.frac (1078903369090923032061) (800359831592118445000) := by simp only [q11EdgeS005G012082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1078903369090923032061 : Int) * 800359831592118445000 = (1078903369090923032061 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X + frequencyEdge 0) = q11EdgeS005G012082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082F00LogArgument_exact : q11EdgeS005G012082F00U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082F00LogArgument := by
  have hBridge1 : q11EdgeS005G012082F00U = N3.frac (1078903369090923032061) (800359831592118445000) := by simp only [q11EdgeS005G012082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1078903369090923032061 : Int) * (1078903369090923032061 : Int) * (640575860026164198494969842909218025000000 : Int) = (1164032479835744492228882824777165633907721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F00U * q11EdgeS005G012082F00U) = N3.frac (1164032479835744492228882824777165633907721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00U ^ 2) = (q11EdgeS005G012082F00U * q11EdgeS005G012082F00U) := pow_two q11EdgeS005G012082F00U
  have hBridge8 : (q11EdgeS005G012082F00U ^ 2) = N3.frac (1164032479835744492228882824777165633907721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1164032479835744492228882824777165633907721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (1963528024477065847674039074777165633907721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082F00U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (1963528024477065847674039074777165633907721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082F00LogArgument = N3.frac (1963528024477065847674039074777165633907721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1963528024477065847674039074777165633907721 : Int) * 640575860026164198494969842909218025000000 = (1963528024477065847674039074777165633907721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082F00U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082F00AtanArgument_exact : q11EdgeS005G012082F00U / q11EdgeS005G012082Y = q11EdgeS005G012082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G012082F00U = N3.frac (1078903369090923032061) (800359831592118445000) := by simp only [q11EdgeS005G012082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1078903369090923032061 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (1078903369090923032061 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F00U / q11EdgeS005G012082Y) = N3.frac (1078903369090923032061) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082F00AtanArgument = N3.frac (1078903369090923032061) (894145147412500000000) := by simp only [q11EdgeS005G012082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1078903369090923032061 : Int) * 894145147412500000000 = (1078903369090923032061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F00U / q11EdgeS005G012082Y) = q11EdgeS005G012082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082F00LogK : Int := 2
def q11EdgeS005G012082F00LogDown : Rat := ((421285367803 : Rat) / 549755813888)
def q11EdgeS005G012082F00LogUp : Rat := ((842570735607 : Rat) / 1099511627776)
def q11EdgeS005G012082F00LogY : Rat := ((-128470446085 : Rat) / 971041181691)
theorem q11EdgeS005G012082F00LogK_exact : logRed q11EdgeS005G012082F00LogArgument = q11EdgeS005G012082F00LogK := by
  have hBridge1 : q11EdgeS005G012082F00LogArgument = N3.frac (1963528024477065847674039074777165633907721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-199184316308360211187089849931991544597319 : Int) * 1963528024477065847674039074777165633907721 + (610550617832827742367978770859469579362374 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082F00LogArgument.num = (1963528024477065847674039074777165633907721 : Int) ∧ q11EdgeS005G012082F00LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (-199184316308360211187089849931991544597319) (610550617832827742367978770859469579362374) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1963528024477065847674039074777165633907721 := by decide +kernel
  have hInt6 : (1963528024477065847674039074777165633907721 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1963528024477065847674039074777165633907721 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1963528024477065847674039074777165633907721 : Int) * 1 * (2562303440104656793979879371636872100000000 : Int) = (1963528024477065847674039074777165633907721 : Int) * 640575860026164198494969842909218025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F00LogArgument / pow2z (2 : Int)) = N3.frac (1963528024477065847674039074777165633907721) (2562303440104656793979879371636872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1963528024477065847674039074777165633907721 : Int) * 3 ≤ (4 : Int) * 2562303440104656793979879371636872100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2562303440104656793979879371636872100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2562303440104656793979879371636872100000000 ≤ (1963528024477065847674039074777165633907721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1963528024477065847674039074777165633907721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G012082F00LogDown_exact : rdn (q11EdgeS005G012082F00LogArgument / pow2z q11EdgeS005G012082F00LogK) = q11EdgeS005G012082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogArgument = N3.frac (1963528024477065847674039074777165633907721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2562303440104656793979879371636872100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1963528024477065847674039074777165633907721 : Int) * 1 * (2562303440104656793979879371636872100000000 : Int) = (1963528024477065847674039074777165633907721 : Int) * 640575860026164198494969842909218025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F00LogArgument / pow2z q11EdgeS005G012082F00LogK) = N3.frac (1963528024477065847674039074777165633907721) (2562303440104656793979879371636872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2562303440104656793979879371636872100000000 : Nat) := by decide +kernel
  have hInt17 : (842570735606 : Int) * 2562303440104656793979879371636872100000000 ≤ (1963528024477065847674039074777165633907721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1963528024477065847674039074777165633907721 : Int) * 1099511627776 < ((842570735606 : Int)+1) * 2562303440104656793979879371636872100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082F00LogArgument / pow2z q11EdgeS005G012082F00LogK)) = N3.frac (842570735606) 1099511627776 := root129_rdn_cert (842570735606 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F00LogDown = N3.frac (421285367803) (549755813888) := by simp only [q11EdgeS005G012082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (842570735606 : Int) * 549755813888 = (421285367803 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082F00LogArgument / pow2z q11EdgeS005G012082F00LogK)) = q11EdgeS005G012082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F00LogUp_exact : rup (q11EdgeS005G012082F00LogArgument / pow2z q11EdgeS005G012082F00LogK) = q11EdgeS005G012082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogArgument = N3.frac (1963528024477065847674039074777165633907721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2562303440104656793979879371636872100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1963528024477065847674039074777165633907721 : Int) * 1 * (2562303440104656793979879371636872100000000 : Int) = (1963528024477065847674039074777165633907721 : Int) * 640575860026164198494969842909218025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F00LogArgument / pow2z q11EdgeS005G012082F00LogK) = N3.frac (1963528024477065847674039074777165633907721) (2562303440104656793979879371636872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2562303440104656793979879371636872100000000 : Nat) := by decide +kernel
  have hInt17 : ((842570735607 : Int)-1) * 2562303440104656793979879371636872100000000 < (1963528024477065847674039074777165633907721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1963528024477065847674039074777165633907721 : Int) * 1099511627776 ≤ (842570735607 : Int) * 2562303440104656793979879371636872100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082F00LogArgument / pow2z q11EdgeS005G012082F00LogK)) = N3.frac (842570735607) 1099511627776 := root129_rup_cert (842570735607 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F00LogUp = N3.frac (842570735607) (1099511627776) := by simp only [q11EdgeS005G012082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (842570735607 : Int) * 1099511627776 = (842570735607 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082F00LogArgument / pow2z q11EdgeS005G012082F00LogK)) = q11EdgeS005G012082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F00LogY_exact : logCoordinate q11EdgeS005G012082F00LogDown = q11EdgeS005G012082F00LogY := by
  have hBridge1 : q11EdgeS005G012082F00LogDown = N3.frac (421285367803) (549755813888) := by simp only [q11EdgeS005G012082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((421285367803 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128470446085 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082F00LogDown - (1 : Rat)) = N3.frac (-128470446085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((421285367803 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (971041181691 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F00LogDown + (1 : Rat)) = N3.frac (971041181691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-128470446085 : Int) * 549755813888 * (971041181691 : Int) = (-128470446085 : Int) * 549755813888 * (971041181691 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082F00LogDown - (1 : Rat)) / (q11EdgeS005G012082F00LogDown + (1 : Rat))) = N3.frac (-128470446085) (971041181691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082F00LogDown = ((q11EdgeS005G012082F00LogDown - (1 : Rat)) / (q11EdgeS005G012082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082F00LogDown = N3.frac (-128470446085) (971041181691) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-128470446085 : Int) * 971041181691 = (-128470446085 : Int) * 971041181691 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082F00LogDown = q11EdgeS005G012082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082F00LogH0 : Rat := ((2749167956332204640865404435417645267089181393865652585240826870977067618823036909010569181325504604938129289274866430412 : Rat) / 2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137)
def q11EdgeS005G012082F00LogH1 : Rat := ((976440667487692459711265971040294048518134877922975123459604350704665231363270971464299944368499 : Rat) / 2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177)
def q11EdgeS005G012082F00LogH2 : Rat := ((3112917081044896022738253999814377111977286181047214156427790393346343392 : Rat) / 15369768517895886600156105726846103274997488824086433896784524797062130085)
def q11EdgeS005G012082F00LogH3 : Rat := ((472150144847646729880273348651781252192112534251 : Rat) / 3260033215995861367129374791686990757901003267657)
def q11EdgeS005G012082F00LogH4 : Rat := ((389654542281255571713308 : Rat) / 3457376913979463469938097)
def q11EdgeS005G012082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F00LogP1 : Rat := ((16504655517278891827225 : Rat) / 942920976539853673619481)
def q11EdgeS005G012082F00LogP2 : Rat := ((272403653744044564358788394751942899251200625 : Rat) / 889099967998871281944374943187361115791182709361)
def q11EdgeS005G012082F00LogP3 : Rat := ((4495928466693573977773581247894079824494797520071129551581312015625 : Rat) / 838351010067048360008514857827969269545317572222896394370064988930661641)
def q11EdgeS005G012082F00LogP4 : Rat := ((74203750573105324205857436520729754818543627232953247978807273365393753449325504000390625 : Rat) / 790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321)
def q11EdgeS005G012082F00LogP5 : Rat := ((1224707341299189520560560068197487235251054179027323148968868165491681268289742698509936235315791113520009765625 : Rat) / 745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401)
def q11EdgeS005G012082F00LogP6 : Rat := ((20213372777625631136379235332986260246512356063141994635967245255044414779597967662923118557435520440463061026662546128260000244140625 : Rat) / 702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881)
theorem q11EdgeS005G012082F00LogH6_exact : hsum (q11EdgeS005G012082F00LogY ^ 2) 6 0 = q11EdgeS005G012082F00LogH6 := by
  have hBridge1 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge8 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082F00LogH5_exact : hsum (q11EdgeS005G012082F00LogY ^ 2) 5 1 = q11EdgeS005G012082F00LogH5 := by
  have hBridge1 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge8 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16504655517278891827225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 942920976539853673619481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH6)) = q11EdgeS005G012082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 5 0 q11EdgeS005G012082F00LogH6 q11EdgeS005G012082F00LogH5 q11EdgeS005G012082F00LogH6_exact hBridge32
theorem q11EdgeS005G012082F00LogH4_exact : hsum (q11EdgeS005G012082F00LogY ^ 2) 4 2 = q11EdgeS005G012082F00LogH4 := by
  have hBridge1 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge8 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogH4 = N3.frac (389654542281255571713308) (3457376913979463469938097) := by simp only [q11EdgeS005G012082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10372130741938390409814291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16504655517278891827225 : Int) * (1 : Int) * (10372130741938390409814291 : Int) = (16504655517278891827225 : Int) * 942920976539853673619481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH5) = N3.frac (16504655517278891827225) (10372130741938390409814291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10372130741938390409814291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3457376913979463469938097 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10372130741938390409814291 + (16504655517278891827225 : Int) * 9) * (3457376913979463469938097 : Int) = (389654542281255571713308 : Int) * 9 * 10372130741938390409814291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH5)) = N3.frac (389654542281255571713308) (3457376913979463469938097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3457376913979463469938097 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3457376913979463469938097 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (389654542281255571713308 : Int) * 3457376913979463469938097 = (389654542281255571713308 : Int) * 3457376913979463469938097 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH5)) = q11EdgeS005G012082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 4 1 q11EdgeS005G012082F00LogH5 q11EdgeS005G012082F00LogH4 q11EdgeS005G012082F00LogH5_exact hBridge32
theorem q11EdgeS005G012082F00LogH3_exact : hsum (q11EdgeS005G012082F00LogY ^ 2) 3 3 = q11EdgeS005G012082F00LogH3 := by
  have hBridge1 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge8 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogH3 = N3.frac (472150144847646729880273348651781252192112534251) (3260033215995861367129374791686990757901003267657) := by simp only [q11EdgeS005G012082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F00LogH4 = N3.frac (389654542281255571713308) (3457376913979463469938097) := by simp only [q11EdgeS005G012082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3457376913979463469938097 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3260033215995861367129374791686990757901003267657 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16504655517278891827225 : Int) * (389654542281255571713308 : Int) * (3260033215995861367129374791686990757901003267657 : Int) = (6431113991095106004648378410782572491969210300 : Int) * 942920976539853673619481 * 3457376913979463469938097 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH4) = N3.frac (6431113991095106004648378410782572491969210300) (3260033215995861367129374791686990757901003267657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3260033215995861367129374791686990757901003267657 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3260033215995861367129374791686990757901003267657 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3260033215995861367129374791686990757901003267657 + (6431113991095106004648378410782572491969210300 : Int) * 7) * (3260033215995861367129374791686990757901003267657 : Int) = (472150144847646729880273348651781252192112534251 : Int) * 7 * 3260033215995861367129374791686990757901003267657 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH4)) = N3.frac (472150144847646729880273348651781252192112534251) (3260033215995861367129374791686990757901003267657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3260033215995861367129374791686990757901003267657 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3260033215995861367129374791686990757901003267657 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (472150144847646729880273348651781252192112534251 : Int) * 3260033215995861367129374791686990757901003267657 = (472150144847646729880273348651781252192112534251 : Int) * 3260033215995861367129374791686990757901003267657 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH4)) = q11EdgeS005G012082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 3 2 q11EdgeS005G012082F00LogH4 q11EdgeS005G012082F00LogH3 q11EdgeS005G012082F00LogH4_exact hBridge32
theorem q11EdgeS005G012082F00LogH2_exact : hsum (q11EdgeS005G012082F00LogY ^ 2) 2 4 = q11EdgeS005G012082F00LogH2 := by
  have hBridge1 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge8 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogH2 = N3.frac (3112917081044896022738253999814377111977286181047214156427790393346343392) (15369768517895886600156105726846103274997488824086433896784524797062130085) := by simp only [q11EdgeS005G012082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F00LogH3 = N3.frac (472150144847646729880273348651781252192112534251) (3260033215995861367129374791686990757901003267657) := by simp only [q11EdgeS005G012082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3260033215995861367129374791686990757901003267657 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3073953703579177320031221145369220654999497764817286779356904959412426017 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16504655517278891827225 : Int) * (472150144847646729880273348651781252192112534251 : Int) * (3073953703579177320031221145369220654999497764817286779356904959412426017 : Int) = (7792675493143740541406570889031291395557683245985475414177086786783475 : Int) * 942920976539853673619481 * 3260033215995861367129374791686990757901003267657 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH3) = N3.frac (7792675493143740541406570889031291395557683245985475414177086786783475) (3073953703579177320031221145369220654999497764817286779356904959412426017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3073953703579177320031221145369220654999497764817286779356904959412426017 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15369768517895886600156105726846103274997488824086433896784524797062130085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3073953703579177320031221145369220654999497764817286779356904959412426017 + (7792675493143740541406570889031291395557683245985475414177086786783475 : Int) * 5) * (15369768517895886600156105726846103274997488824086433896784524797062130085 : Int) = (3112917081044896022738253999814377111977286181047214156427790393346343392 : Int) * 5 * 3073953703579177320031221145369220654999497764817286779356904959412426017 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH3)) = N3.frac (3112917081044896022738253999814377111977286181047214156427790393346343392) (15369768517895886600156105726846103274997488824086433896784524797062130085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15369768517895886600156105726846103274997488824086433896784524797062130085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15369768517895886600156105726846103274997488824086433896784524797062130085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3112917081044896022738253999814377111977286181047214156427790393346343392 : Int) * 15369768517895886600156105726846103274997488824086433896784524797062130085 = (3112917081044896022738253999814377111977286181047214156427790393346343392 : Int) * 15369768517895886600156105726846103274997488824086433896784524797062130085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH3)) = q11EdgeS005G012082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 2 3 q11EdgeS005G012082F00LogH3 q11EdgeS005G012082F00LogH2 q11EdgeS005G012082F00LogH3_exact hBridge32
theorem q11EdgeS005G012082F00LogH1_exact : hsum (q11EdgeS005G012082F00LogY ^ 2) 1 5 = q11EdgeS005G012082F00LogH1 := by
  have hBridge1 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge8 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogH1 = N3.frac (976440667487692459711265971040294048518134877922975123459604350704665231363270971464299944368499) (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177) := by simp only [q11EdgeS005G012082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F00LogH2 = N3.frac (3112917081044896022738253999814377111977286181047214156427790393346343392) (15369768517895886600156105726846103274997488824086433896784524797062130085) := by simp only [q11EdgeS005G012082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15369768517895886600156105726846103274997488824086433896784524797062130085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16504655517278891827225 : Int) * (3112917081044896022738253999814377111977286181047214156427790393346343392 : Int) * (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 : Int) = (10275524815299869279822161157805056596605767918058665548019086289549071999623791370973436889440 : Int) * 942920976539853673619481 * 15369768517895886600156105726846103274997488824086433896784524797062130085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH2) = N3.frac (10275524815299869279822161157805056596605767918058665548019086289549071999623791370973436889440) (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 + (10275524815299869279822161157805056596605767918058665548019086289549071999623791370973436889440 : Int) * 3) * (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 : Int) = (976440667487692459711265971040294048518134877922975123459604350704665231363270971464299944368499 : Int) * 3 * 2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH2)) = N3.frac (976440667487692459711265971040294048518134877922975123459604350704665231363270971464299944368499) (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (976440667487692459711265971040294048518134877922975123459604350704665231363270971464299944368499 : Int) * 2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 = (976440667487692459711265971040294048518134877922975123459604350704665231363270971464299944368499 : Int) * 2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH2)) = q11EdgeS005G012082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 1 4 q11EdgeS005G012082F00LogH2 q11EdgeS005G012082F00LogH1 q11EdgeS005G012082F00LogH2_exact hBridge32
theorem q11EdgeS005G012082F00LogH0_exact : hsum (q11EdgeS005G012082F00LogY ^ 2) 0 6 = q11EdgeS005G012082F00LogH0 := by
  have hBridge1 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge8 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F00LogH0 = N3.frac (2749167956332204640865404435417645267089181393865652585240826870977067618823036909010569181325504604938129289274866430412) (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137) := by simp only [q11EdgeS005G012082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F00LogH1 = N3.frac (976440667487692459711265971040294048518134877922975123459604350704665231363270971464299944368499) (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177) := by simp only [q11EdgeS005G012082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16504655517278891827225 : Int) * (976440667487692459711265971040294048518134877922975123459604350704665231363270971464299944368499 : Int) * (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 : Int) = (16115816849946227206705287336272281059758492028754068312114255918484824869301475473051037664348819546699379534840585275 : Int) * 942920976539853673619481 * 2898495428017177771294331429647466975764587330014749373734755793245348478090941540279979522437177 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH1) = N3.frac (16115816849946227206705287336272281059758492028754068312114255918484824869301475473051037664348819546699379534840585275) (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 + (16115816849946227206705287336272281059758492028754068312114255918484824869301475473051037664348819546699379534840585275 : Int) * 1) * (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 : Int) = (2749167956332204640865404435417645267089181393865652585240826870977067618823036909010569181325504604938129289274866430412 : Int) * 1 * 2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH1)) = N3.frac (2749167956332204640865404435417645267089181393865652585240826870977067618823036909010569181325504604938129289274866430412) (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2749167956332204640865404435417645267089181393865652585240826870977067618823036909010569181325504604938129289274866430412 : Int) * 2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 = (2749167956332204640865404435417645267089181393865652585240826870977067618823036909010569181325504604938129289274866430412 : Int) * 2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F00LogY ^ 2) * q11EdgeS005G012082F00LogH1)) = q11EdgeS005G012082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 0 5 q11EdgeS005G012082F00LogH1 q11EdgeS005G012082F00LogH0 q11EdgeS005G012082F00LogH1_exact hBridge32
theorem q11EdgeS005G012082F00LogP0_exact : (q11EdgeS005G012082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F00LogP0 := by
  have hBridge1 : q11EdgeS005G012082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082F00LogP1_exact : (q11EdgeS005G012082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F00LogP1 := by
  have hBridge1 : q11EdgeS005G012082F00LogP1 = N3.frac (16504655517278891827225) (942920976539853673619481) := by simp only [q11EdgeS005G012082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge10 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16504655517278891827225 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 1 * 942920976539853673619481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F00LogP0 * (q11EdgeS005G012082F00LogY ^ 2)) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16504655517278891827225 : Int) * 942920976539853673619481 = (16504655517278891827225 : Int) * 942920976539853673619481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F00LogP0 * (q11EdgeS005G012082F00LogY ^ 2)) = q11EdgeS005G012082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 0 q11EdgeS005G012082F00LogP0 q11EdgeS005G012082F00LogP1 q11EdgeS005G012082F00LogP0_exact hBridge19
theorem q11EdgeS005G012082F00LogP2_exact : (q11EdgeS005G012082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F00LogP2 := by
  have hBridge1 : q11EdgeS005G012082F00LogP2 = N3.frac (272403653744044564358788394751942899251200625) (889099967998871281944374943187361115791182709361) := by simp only [q11EdgeS005G012082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F00LogP1 = N3.frac (16504655517278891827225) (942920976539853673619481) := by simp only [q11EdgeS005G012082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge10 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge9.trans hBridge8
  have hInt11 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (889099967998871281944374943187361115791182709361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16504655517278891827225 : Int) * (16504655517278891827225 : Int) * (889099967998871281944374943187361115791182709361 : Int) = (272403653744044564358788394751942899251200625 : Int) * 942920976539853673619481 * 942920976539853673619481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F00LogP1 * (q11EdgeS005G012082F00LogY ^ 2)) = N3.frac (272403653744044564358788394751942899251200625) (889099967998871281944374943187361115791182709361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889099967998871281944374943187361115791182709361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (889099967998871281944374943187361115791182709361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (272403653744044564358788394751942899251200625 : Int) * 889099967998871281944374943187361115791182709361 = (272403653744044564358788394751942899251200625 : Int) * 889099967998871281944374943187361115791182709361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F00LogP1 * (q11EdgeS005G012082F00LogY ^ 2)) = q11EdgeS005G012082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 1 q11EdgeS005G012082F00LogP1 q11EdgeS005G012082F00LogP2 q11EdgeS005G012082F00LogP1_exact hBridge19
theorem q11EdgeS005G012082F00LogP3_exact : (q11EdgeS005G012082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F00LogP3 := by
  have hBridge1 : q11EdgeS005G012082F00LogP3 = N3.frac (4495928466693573977773581247894079824494797520071129551581312015625) (838351010067048360008514857827969269545317572222896394370064988930661641) := by simp only [q11EdgeS005G012082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F00LogP2 = N3.frac (272403653744044564358788394751942899251200625) (889099967998871281944374943187361115791182709361) := by simp only [q11EdgeS005G012082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge10 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge9.trans hBridge8
  have hInt11 : (889099967998871281944374943187361115791182709361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (838351010067048360008514857827969269545317572222896394370064988930661641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (272403653744044564358788394751942899251200625 : Int) * (16504655517278891827225 : Int) * (838351010067048360008514857827969269545317572222896394370064988930661641 : Int) = (4495928466693573977773581247894079824494797520071129551581312015625 : Int) * 889099967998871281944374943187361115791182709361 * 942920976539853673619481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F00LogP2 * (q11EdgeS005G012082F00LogY ^ 2)) = N3.frac (4495928466693573977773581247894079824494797520071129551581312015625) (838351010067048360008514857827969269545317572222896394370064988930661641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838351010067048360008514857827969269545317572222896394370064988930661641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (838351010067048360008514857827969269545317572222896394370064988930661641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4495928466693573977773581247894079824494797520071129551581312015625 : Int) * 838351010067048360008514857827969269545317572222896394370064988930661641 = (4495928466693573977773581247894079824494797520071129551581312015625 : Int) * 838351010067048360008514857827969269545317572222896394370064988930661641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F00LogP2 * (q11EdgeS005G012082F00LogY ^ 2)) = q11EdgeS005G012082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 2 q11EdgeS005G012082F00LogP2 q11EdgeS005G012082F00LogP3 q11EdgeS005G012082F00LogP2_exact hBridge19
theorem q11EdgeS005G012082F00LogP4_exact : (q11EdgeS005G012082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F00LogP4 := by
  have hBridge1 : q11EdgeS005G012082F00LogP4 = N3.frac (74203750573105324205857436520729754818543627232953247978807273365393753449325504000390625) (790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321) := by simp only [q11EdgeS005G012082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F00LogP3 = N3.frac (4495928466693573977773581247894079824494797520071129551581312015625) (838351010067048360008514857827969269545317572222896394370064988930661641) := by simp only [q11EdgeS005G012082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge10 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge9.trans hBridge8
  have hInt11 : (838351010067048360008514857827969269545317572222896394370064988930661641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4495928466693573977773581247894079824494797520071129551581312015625 : Int) * (16504655517278891827225 : Int) * (790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321 : Int) = (74203750573105324205857436520729754818543627232953247978807273365393753449325504000390625 : Int) * 838351010067048360008514857827969269545317572222896394370064988930661641 * 942920976539853673619481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F00LogP3 * (q11EdgeS005G012082F00LogY ^ 2)) = N3.frac (74203750573105324205857436520729754818543627232953247978807273365393753449325504000390625) (790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74203750573105324205857436520729754818543627232953247978807273365393753449325504000390625 : Int) * 790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321 = (74203750573105324205857436520729754818543627232953247978807273365393753449325504000390625 : Int) * 790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F00LogP3 * (q11EdgeS005G012082F00LogY ^ 2)) = q11EdgeS005G012082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 3 q11EdgeS005G012082F00LogP3 q11EdgeS005G012082F00LogP4 q11EdgeS005G012082F00LogP3_exact hBridge19
theorem q11EdgeS005G012082F00LogP5_exact : (q11EdgeS005G012082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F00LogP5 := by
  have hBridge1 : q11EdgeS005G012082F00LogP5 = N3.frac (1224707341299189520560560068197487235251054179027323148968868165491681268289742698509936235315791113520009765625) (745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401) := by simp only [q11EdgeS005G012082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F00LogP4 = N3.frac (74203750573105324205857436520729754818543627232953247978807273365393753449325504000390625) (790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321) := by simp only [q11EdgeS005G012082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge10 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge9.trans hBridge8
  have hInt11 : (790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74203750573105324205857436520729754818543627232953247978807273365393753449325504000390625 : Int) * (16504655517278891827225 : Int) * (745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401 : Int) = (1224707341299189520560560068197487235251054179027323148968868165491681268289742698509936235315791113520009765625 : Int) * 790498753095593937625726753540218266117614726367658920109478852703276857661165874621812597028321 * 942920976539853673619481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F00LogP4 * (q11EdgeS005G012082F00LogY ^ 2)) = N3.frac (1224707341299189520560560068197487235251054179027323148968868165491681268289742698509936235315791113520009765625) (745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1224707341299189520560560068197487235251054179027323148968868165491681268289742698509936235315791113520009765625 : Int) * 745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401 = (1224707341299189520560560068197487235251054179027323148968868165491681268289742698509936235315791113520009765625 : Int) * 745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F00LogP4 * (q11EdgeS005G012082F00LogY ^ 2)) = q11EdgeS005G012082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 4 q11EdgeS005G012082F00LogP4 q11EdgeS005G012082F00LogP5 q11EdgeS005G012082F00LogP4_exact hBridge19
theorem q11EdgeS005G012082F00LogP6_exact : (q11EdgeS005G012082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F00LogP6 := by
  have hBridge1 : q11EdgeS005G012082F00LogP6 = N3.frac (20213372777625631136379235332986260246512356063141994635967245255044414779597967662923118557435520440463061026662546128260000244140625) (702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881) := by simp only [q11EdgeS005G012082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F00LogP5 = N3.frac (1224707341299189520560560068197487235251054179027323148968868165491681268289742698509936235315791113520009765625) (745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401) := by simp only [q11EdgeS005G012082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge10 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge9.trans hBridge8
  have hInt11 : (745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1224707341299189520560560068197487235251054179027323148968868165491681268289742698509936235315791113520009765625 : Int) * (16504655517278891827225 : Int) * (702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881 : Int) = (20213372777625631136379235332986260246512356063141994635967245255044414779597967662923118557435520440463061026662546128260000244140625 : Int) * 745377856222434112816008858567647178008024427773699595526012531379613489260109663692050402816678850561299066292734321401 * 942920976539853673619481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F00LogP5 * (q11EdgeS005G012082F00LogY ^ 2)) = N3.frac (20213372777625631136379235332986260246512356063141994635967245255044414779597967662923118557435520440463061026662546128260000244140625) (702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20213372777625631136379235332986260246512356063141994635967245255044414779597967662923118557435520440463061026662546128260000244140625 : Int) * 702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881 = (20213372777625631136379235332986260246512356063141994635967245255044414779597967662923118557435520440463061026662546128260000244140625 : Int) * 702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F00LogP5 * (q11EdgeS005G012082F00LogY ^ 2)) = q11EdgeS005G012082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00LogY ^ 2) 5 q11EdgeS005G012082F00LogP5 q11EdgeS005G012082F00LogP6 q11EdgeS005G012082F00LogP5_exact hBridge19
def q11EdgeS005G012082F00LogPositive : QI := ⟨((9621848533 : Rat) / 8589934592), ((1231596612243 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F00LogPositive_exact : logPos q11EdgeS005G012082F00LogArgument q11EdgeS005G012082F00LogK = q11EdgeS005G012082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082F00LogArgument q11EdgeS005G012082F00LogK q11EdgeS005G012082F00LogDown q11EdgeS005G012082F00LogUp q11EdgeS005G012082F00LogY q11EdgeS005G012082F00LogH0 q11EdgeS005G012082F00LogP6 q11EdgeS005G012082F00LogPositive
    q11EdgeS005G012082F00LogDown_exact q11EdgeS005G012082F00LogUp_exact q11EdgeS005G012082F00LogY_exact q11EdgeS005G012082F00LogH0_exact q11EdgeS005G012082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F00LogDown = N3.frac (421285367803) (549755813888) := by simp only [q11EdgeS005G012082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F00LogUp = N3.frac (842570735607) (1099511627776) := by simp only [q11EdgeS005G012082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F00LogY = N3.frac (-128470446085) (971041181691) := by simp only [q11EdgeS005G012082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082F00LogH0 = N3.frac (2749167956332204640865404435417645267089181393865652585240826870977067618823036909010569181325504604938129289274866430412) (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137) := by simp only [q11EdgeS005G012082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F00LogP6 = N3.frac (20213372777625631136379235332986260246512356063141994635967245255044414779597967662923118557435520440463061026662546128260000244140625) (702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881) := by simp only [q11EdgeS005G012082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (421285367803 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (971041181691 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-128470446085 : Int) * 1 < (0 : Int) * 971041181691 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082F00LogY) = N3.frac (128470446085) (971041181691) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-128470446085) (971041181691))
  have hInt18 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-128470446085 : Int) * (2749167956332204640865404435417645267089181393865652585240826870977067618823036909010569181325504604938129289274866430412 : Int) * (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 : Int) = (-353186833712586130663485728262042460743236103147402470185522515268678616795404294375007378704640828184123163618546096493821250337020 : Int) * 971041181691 * 2733052139482258413658699148081372986029422901836898516928712615058582793953735433537518143661155785391429909740025845137 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0) = N3.frac (-353186833712586130663485728262042460743236103147402470185522515268678616795404294375007378704640828184123163618546096493821250337020) (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-353186833712586130663485728262042460743236103147402470185522515268678616795404294375007378704640828184123163618546096493821250337020 : Int) * (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 : Int) = (-706373667425172261326971456524084921486472206294804940371045030537357233590808588750014757409281656368246327237092192987642500674040 : Int) * 1 * 2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) = N3.frac (-706373667425172261326971456524084921486472206294804940371045030537357233590808588750014757409281656368246327237092192987642500674040) (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (682479219841491262389385774920024453699665760403575459561749073299078213161688370669791554575131824630411245228848067208912032504451872472768238860162161771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128470446085 : Int) * (20213372777625631136379235332986260246512356063141994635967245255044414779597967662923118557435520440463061026662546128260000244140625 : Int) * (682479219841491262389385774920024453699665760403575459561749073299078213161688370669791554575131824630411245228848067208912032504451872472768238860162161771 : Int) = (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125 : Int) * 971041181691 * 702832416080440220668459561900000301250627960998279782031136889461707209041269990404530527532386116285146962140848191658295830883581706028812881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) = N3.frac (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125) (682479219841491262389385774920024453699665760403575459561749073299078213161688370669791554575131824630411245228848067208912032504451872472768238860162161771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (971041181691 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-128470446085 : Int) * (-128470446085 : Int) * (942920976539853673619481 : Int) = (16504655517278891827225 : Int) * 971041181691 * 971041181691 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) = N3.frac (16504655517278891827225) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082F00LogY ^ 2) = (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogY) := pow_two q11EdgeS005G012082F00LogY
  have hBridge39 : (q11EdgeS005G012082F00LogY ^ 2) = N3.frac (16504655517278891827225) (942920976539853673619481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 942920976539853673619481 - (16504655517278891827225 : Int) * 1) * (942920976539853673619481 : Int) = (926416321022574781792256 : Int) * 1 * 942920976539853673619481 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2)) = N3.frac (926416321022574781792256) (942920976539853673619481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (682479219841491262389385774920024453699665760403575459561749073299078213161688370669791554575131824630411245228848067208912032504451872472768238860162161771 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (942920976539853673619481 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (670533272406405250581042509792977637268414115372721026004609508871124889813219588310063581256028311673877708434156707689958782996080064803832186531842359296 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (926416321022574781792256 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125 : Int) * 942920976539853673619481 * (670533272406405250581042509792977637268414115372721026004609508871124889813219588310063581256028311673877708434156707689958782996080064803832186531842359296 : Int) = (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125 : Int) * 682479219841491262389385774920024453699665760403575459561749073299078213161688370669791554575131824630411245228848067208912032504451872472768238860162161771 * (926416321022574781792256 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))) = N3.frac (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125) (670533272406405250581042509792977637268414115372721026004609508871124889813219588310063581256028311673877708434156707689958782996080064803832186531842359296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (670533272406405250581042509792977637268414115372721026004609508871124889813219588310063581256028311673877708434156707689958782996080064803832186531842359296 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125 : Int) * (335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648 : Int) = (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125 : Int) * 1 * 670533272406405250581042509792977637268414115372721026004609508871124889813219588310063581256028311673877708434156707689958782996080064803832186531842359296 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2)))) = N3.frac (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125) (335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G012082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G012082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G012082F00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((842570735607 : Int) * 549755813888 - (421285367803 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082F00LogUp - q11EdgeS005G012082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (842570735606 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (421285367803 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (842570735606 : Int) = (1 : Int) * 1099511627776 * (421285367803 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F00LogUp - q11EdgeS005G012082F00LogDown) / q11EdgeS005G012082F00LogDown) = N3.frac (1) (842570735606) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-706373667425172261326971456524084921486472206294804940371045030537357233590808588750014757409281656368246327237092192987642500674040 : Int) * 335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648 - (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125 : Int) * 2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667) * (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) = (-981594141393442821997417086888497303108381475877935232459927990282337067842090184873660146810493266811670917210655638931479295432563422338696258612306085735 : Int) * 2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 * 335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) = N3.frac (-981594141393442821997417086888497303108381475877935232459927990282337067842090184873660146810493266811670917210655638931479295432563422338696258612306085735) (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-981594141393442821997417086888497303108381475877935232459927990282337067842090184873660146810493266811670917210655638931479295432563422338696258612306085735 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128) * (1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 : Int) = (1969798363803876158126084880718290233473288734220068137314722996523866969500693942975751290648782457041350110988368467290355237801155967664774665634555348093671068224776301 : Int) * 3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) + ((q11EdgeS005G012082F00LogK : Rat) * L2.lo)) = N3.frac (1969798363803876158126084880718290233473288734220068137314722996523866969500693942975751290648782457041350110988368467290355237801155967664774665634555348093671068224776301) (1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-706373667425172261326971456524084921486472206294804940371045030537357233590808588750014757409281656368246327237092192987642500674040 : Int) * 335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648 + (2596821017623960339220305834959938369045344448896206477579389183364155563222717862615137956133083004610425134059915379859451856226955001220703125 : Int) * 2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667) * (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) = (-981594141336312759609689959425650574739262831758937654584211447775590505808078762482760353832960231776743091109226285982161157075655481501703248585450616985 : Int) * 2653906179145967966928570315514791419779736048694480230424902465733825037432595625365849810604081414941335294538156167262713445786667 * 335266636203202625290521254896488818634207057686360513002304754435562444906609794155031790628014155836938854217078353844979391498040032401916093265921179648 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) = N3.frac (-981594141336312759609689959425650574739262831758937654584211447775590505808078762482760353832960231776743091109226285982161157075655481501703248585450616985) (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (842570735606 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-981594141336312759609689959425650574739262831758937654584211447775590505808078762482760353832960231776743091109226285982161157075655481501703248585450616985 : Int) * 842570735606 + (1 : Int) * 3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128) * (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) = (-981594141331935758555193607568413396215164618426886951024791906238799401702741211438884907811070058475574838815609220696294184341242402427191938342439123097 : Int) * 3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 * 842570735606 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) + ((q11EdgeS005G012082F00LogUp - q11EdgeS005G012082F00LogDown) / q11EdgeS005G012082F00LogDown)) = N3.frac (-981594141331935758555193607568413396215164618426886951024791906238799401702741211438884907811070058475574838815609220696294184341242402427191938342439123097) (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-981594141331935758555193607568413396215164618426886951024791906238799401702741211438884907811070058475574838815609220696294184341242402427191938342439123097 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128) * (1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 : Int) = (1969798363833205011470811131040896494082728739073684391856639194926575784801349154439850036370298410013527033685847109593630234503396312521081631883460455282297431050098579 : Int) * 3687932998235228878195733803861377004976277634549965643025352298791186893972707735705349696908155714206327396387861892294773306478440356421077025925132976128 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) + ((q11EdgeS005G012082F00LogUp - q11EdgeS005G012082F00LogDown) / q11EdgeS005G012082F00LogDown)) + ((q11EdgeS005G012082F00LogK : Rat) * L2.hi)) = N3.frac (1969798363833205011470811131040896494082728739073684391856639194926575784801349154439850036370298410013527033685847109593630234503396312521081631883460455282297431050098579) (1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1231596612224 : Int) * 1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 ≤ (1969798363803876158126084880718290233473288734220068137314722996523866969500693942975751290648782457041350110988368467290355237801155967664774665634555348093671068224776301 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1969798363803876158126084880718290233473288734220068137314722996523866969500693942975751290648782457041350110988368467290355237801155967664774665634555348093671068224776301 : Int) * 1099511627776 < ((1231596612224 : Int)+1) * 1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) + ((q11EdgeS005G012082F00LogK : Rat) * L2.lo))) = N3.frac (1231596612224) 1099511627776 := root129_rdn_cert (1231596612224 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1231596612243 : Int)-1) * 1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 < (1969798363833205011470811131040896494082728739073684391856639194926575784801349154439850036370298410013527033685847109593630234503396312521081631883460455282297431050098579 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1969798363833205011470811131040896494082728739073684391856639194926575784801349154439850036370298410013527033685847109593630234503396312521081631883460455282297431050098579 : Int) * 1099511627776 ≤ (1231596612243 : Int) * 1758543490522016944024912740641296865928782288813574620735813283343881079660753124096560333684995514968074510759287782809626248587818315706766617739264000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) + ((q11EdgeS005G012082F00LogUp - q11EdgeS005G012082F00LogDown) / q11EdgeS005G012082F00LogDown)) + ((q11EdgeS005G012082F00LogK : Rat) * L2.hi))) = N3.frac (1231596612243) 1099511627776 := root129_rup_cert (1231596612243 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082F00LogPositive.lo = N3.frac (9621848533) (8589934592) := by simp only [q11EdgeS005G012082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082F00LogPositive.hi = N3.frac (1231596612243) (1099511627776) := by simp only [q11EdgeS005G012082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1231596612224 : Int) * 8589934592 = (9621848533 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) + ((q11EdgeS005G012082F00LogK : Rat) * L2.lo))) = q11EdgeS005G012082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1231596612243 : Int) * 1099511627776 = (1231596612243 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082F00LogY * q11EdgeS005G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F00LogY) * q11EdgeS005G012082F00LogP6) / ((1 : Rat) - (q11EdgeS005G012082F00LogY ^ 2))))) + ((q11EdgeS005G012082F00LogUp - q11EdgeS005G012082F00LogDown) / q11EdgeS005G012082F00LogDown)) + ((q11EdgeS005G012082F00LogK : Rat) * L2.hi))) = q11EdgeS005G012082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082F00LogValue : QI := ⟨((9621848533 : Rat) / 8589934592), ((1231596612243 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F00LogValue_exact : logI q11EdgeS005G012082F00LogArgument = q11EdgeS005G012082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082F00LogArgument q11EdgeS005G012082F00LogK q11EdgeS005G012082F00LogPositive q11EdgeS005G012082F00LogValue q11EdgeS005G012082F00LogK_exact q11EdgeS005G012082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F00LogArgument = N3.frac (1963528024477065847674039074777165633907721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (1963528024477065847674039074777165633907721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F00LogPositive.lo = N3.frac (9621848533) (8589934592) := by simp only [q11EdgeS005G012082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082F00LogPositive.hi = N3.frac (1231596612243) (1099511627776) := by simp only [q11EdgeS005G012082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082F00LogValue.lo = N3.frac (9621848533) (8589934592) := by simp only [q11EdgeS005G012082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082F00LogValue.hi = N3.frac (1231596612243) (1099511627776) := by simp only [q11EdgeS005G012082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9621848533 : Int) * 8589934592 = (9621848533 : Int) * 8589934592 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F00LogPositive.lo = q11EdgeS005G012082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1231596612243 : Int) * 1099511627776 = (1231596612243 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082F00LogPositive.hi = q11EdgeS005G012082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082F00AtanMagnitude : Rat := ((1078903369090923032061 : Rat) / 894145147412500000000)
def q11EdgeS005G012082F00AtanReduced : Rat := ((894145147412500000000 : Rat) / 1078903369090923032061)
def q11EdgeS005G012082F00AtanRatio : Rat := ((339870482377230903817 : Rat) / 6998048918601192128244)
def q11EdgeS005G012082F00AtanDown : Rat := ((6674923819 : Rat) / 137438953472)
def q11EdgeS005G012082F00AtanUp : Rat := ((53399390553 : Rat) / 1099511627776)
def q11EdgeS005G012082F00AtanIndex : Nat := 3
theorem q11EdgeS005G012082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082F00AtanArgument = q11EdgeS005G012082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082F00AtanArgument = N3.frac (1078903369090923032061) (894145147412500000000) := by simp only [q11EdgeS005G012082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (1078903369090923032061 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082F00AtanMagnitude = N3.frac (1078903369090923032061) (894145147412500000000) := by simp only [q11EdgeS005G012082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1078903369090923032061 : Int) * 894145147412500000000 = (1078903369090923032061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082F00AtanArgument = q11EdgeS005G012082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082F00AtanMagnitude = q11EdgeS005G012082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G012082F00AtanMagnitude = N3.frac (1078903369090923032061) (894145147412500000000) := by simp only [q11EdgeS005G012082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 894145147412500000000 < (1078903369090923032061 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1078903369090923032061 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1078903369090923032061 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 894145147412500000000 * (1078903369090923032061 : Int) = (894145147412500000000 : Int) * 1 * (1078903369090923032061 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G012082F00AtanMagnitude) = N3.frac (894145147412500000000) (1078903369090923032061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G012082F00AtanReduced = N3.frac (894145147412500000000) (1078903369090923032061) := by simp only [q11EdgeS005G012082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1078903369090923032061 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1078903369090923032061 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (894145147412500000000 : Int) * 1078903369090923032061 = (894145147412500000000 : Int) * 1078903369090923032061 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G012082F00AtanMagnitude) = q11EdgeS005G012082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G012082F00AtanIndex_exact : atIdx q11EdgeS005G012082F00AtanReduced = q11EdgeS005G012082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G012082F00AtanReduced = N3.frac (894145147412500000000) (1078903369090923032061) := by simp only [q11EdgeS005G012082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1078903369090923032061 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1078903369090923032061 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1078903369090923032061 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1078903369090923032061 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1078903369090923032061 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1078903369090923032061 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G012082F00AtanIndex]
theorem q11EdgeS005G012082F00AtanRatio_exact : (q11EdgeS005G012082F00AtanReduced - (q11EdgeS005G012082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082F00AtanReduced * ((q11EdgeS005G012082F00AtanIndex : Rat) / 4)) = q11EdgeS005G012082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G012082F00AtanReduced = N3.frac (894145147412500000000) (1078903369090923032061) := by simp only [q11EdgeS005G012082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G012082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G012082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G012082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1078903369090923032061 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4315613476363692128244 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((894145147412500000000 : Int) * 4 - (3 : Int) * 1078903369090923032061) * (4315613476363692128244 : Int) = (339870482377230903817 : Int) * 1078903369090923032061 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082F00AtanReduced - ((q11EdgeS005G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (339870482377230903817) (4315613476363692128244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1078903369090923032061 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (359634456363641010687 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (894145147412500000000 : Int) * (3 : Int) * (359634456363641010687 : Int) = (223536286853125000000 : Int) * 1078903369090923032061 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F00AtanReduced * ((q11EdgeS005G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (223536286853125000000) (359634456363641010687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (359634456363641010687 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (359634456363641010687 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 359634456363641010687 + (223536286853125000000 : Int) * 1) * (359634456363641010687 : Int) = (583170743216766010687 : Int) * 1 * 359634456363641010687 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082F00AtanReduced * ((q11EdgeS005G012082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (583170743216766010687) (359634456363641010687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4315613476363692128244 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (359634456363641010687 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6998048918601192128244 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (583170743216766010687 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (339870482377230903817 : Int) * 359634456363641010687 * (6998048918601192128244 : Int) = (339870482377230903817 : Int) * 4315613476363692128244 * (583170743216766010687 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082F00AtanReduced - ((q11EdgeS005G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F00AtanReduced * ((q11EdgeS005G012082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (339870482377230903817) (6998048918601192128244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082F00AtanRatio = N3.frac (339870482377230903817) (6998048918601192128244) := by simp only [q11EdgeS005G012082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6998048918601192128244 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6998048918601192128244 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (339870482377230903817 : Int) * 6998048918601192128244 = (339870482377230903817 : Int) * 6998048918601192128244 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082F00AtanReduced - ((q11EdgeS005G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F00AtanReduced * ((q11EdgeS005G012082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082F00AtanDown_exact : rdn q11EdgeS005G012082F00AtanRatio = q11EdgeS005G012082F00AtanDown := by
  have hBridge1 : q11EdgeS005G012082F00AtanRatio = N3.frac (339870482377230903817) (6998048918601192128244) := by simp only [q11EdgeS005G012082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6998048918601192128244 : Nat) := by decide +kernel
  have hInt3 : (53399390552 : Int) * 6998048918601192128244 ≤ (339870482377230903817 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (339870482377230903817 : Int) * 1099511627776 < ((53399390552 : Int)+1) * 6998048918601192128244 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082F00AtanRatio) = N3.frac (53399390552) 1099511627776 := root129_rdn_cert (53399390552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (53399390552 : Int) * 137438953472 = (6674923819 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082F00AtanRatio) = q11EdgeS005G012082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082F00AtanUp_exact : rup q11EdgeS005G012082F00AtanRatio = q11EdgeS005G012082F00AtanUp := by
  have hBridge1 : q11EdgeS005G012082F00AtanRatio = N3.frac (339870482377230903817) (6998048918601192128244) := by simp only [q11EdgeS005G012082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6998048918601192128244 : Nat) := by decide +kernel
  have hInt3 : ((53399390553 : Int)-1) * 6998048918601192128244 < (339870482377230903817 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (339870482377230903817 : Int) * 1099511627776 ≤ (53399390553 : Int) * 6998048918601192128244 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082F00AtanRatio) = N3.frac (53399390553) 1099511627776 := root129_rup_cert (53399390553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F00AtanUp = N3.frac (53399390553) (1099511627776) := by simp only [q11EdgeS005G012082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (53399390553 : Int) * 1099511627776 = (53399390553 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082F00AtanRatio) = q11EdgeS005G012082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082F00AtanH0 : Rat := ((8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G012082F00AtanH1 : Rat := ((146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G012082F00AtanH2 : Rat := ((4662955849243213021009411574766615237522027772515386958875824107036877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G012082F00AtanH3 : Rat := ((35259701274869920178978674004319750523753477519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G012082F00AtanH4 : Rat := ((207383133774359307499775 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G012082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F00AtanP1 : Rat := ((44554607989453544761 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G012082F00AtanP2 : Rat := ((1985113093093877642184845094108230547121 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G012082F00AtanP3 : Rat := ((88445935677529319166842616130469994651440487481295893183081 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G012082F00AtanP4 : Rat := ((3940673992372742122291023256684317043479366372434059344688219200078111001388641 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G012082F00AtanP5 : Rat := ((175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G012082F00AtanP6 : Rat := ((7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G012082F00AtanH6_exact : hsum (-q11EdgeS005G012082F00AtanDown ^ 2) 6 0 = q11EdgeS005G012082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge8 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (-44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082F00AtanH5_exact : hsum (-q11EdgeS005G012082F00AtanDown ^ 2) 5 1 = q11EdgeS005G012082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge8 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (-44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-44554607989453544761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH6)) = q11EdgeS005G012082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F00AtanDown ^ 2) 5 0 q11EdgeS005G012082F00AtanH6 q11EdgeS005G012082F00AtanH5 q11EdgeS005G012082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1cb21648991e172 : q11EdgeS005G012082F00AtanH4 = N3.frac (207383133774359307499775) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanH4_exact : hsum (-q11EdgeS005G012082F00AtanDown ^ 2) 4 2 = q11EdgeS005G012082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge8 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (-44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F00AtanH4 = N3.frac (207383133774359307499775) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a1cb21648991e172
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-44554607989453544761 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-44554607989453544761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH5) = N3.frac (-44554607989453544761) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-44554607989453544761 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207383133774359307499775 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH5)) = N3.frac (207383133774359307499775) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207383133774359307499775 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207383133774359307499775 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH5)) = q11EdgeS005G012082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F00AtanDown ^ 2) 4 1 q11EdgeS005G012082F00AtanH5 q11EdgeS005G012082F00AtanH4 q11EdgeS005G012082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e03f970673bbfaf : q11EdgeS005G012082F00AtanH3 = N3.frac (35259701274869920178978674004319750523753477519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanH3_exact : hsum (-q11EdgeS005G012082F00AtanDown ^ 2) 3 3 = q11EdgeS005G012082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge8 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (-44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F00AtanH3 = N3.frac (35259701274869920178978674004319750523753477519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8e03f970673bbfaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F00AtanH4 = N3.frac (207383133774359307499775) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a1cb21648991e172
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-44554607989453544761 : Int) * (207383133774359307499775 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-9239874228940982459129105650750585959928775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH4) = N3.frac (-9239874228940982459129105650750585959928775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-9239874228940982459129105650750585959928775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35259701274869920178978674004319750523753477519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH4)) = N3.frac (35259701274869920178978674004319750523753477519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35259701274869920178978674004319750523753477519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35259701274869920178978674004319750523753477519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH4)) = q11EdgeS005G012082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F00AtanDown ^ 2) 3 2 q11EdgeS005G012082F00AtanH4 q11EdgeS005G012082F00AtanH3 q11EdgeS005G012082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3ad0b7be95ca3edb : q11EdgeS005G012082F00AtanH2 = N3.frac (4662955849243213021009411574766615237522027772515386958875824107036877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanH2_exact : hsum (-q11EdgeS005G012082F00AtanDown ^ 2) 2 4 = q11EdgeS005G012082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge8 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (-44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F00AtanH2 = N3.frac (4662955849243213021009411574766615237522027772515386958875824107036877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3ad0b7be95ca3edb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F00AtanH3 = N3.frac (35259701274869920178978674004319750523753477519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8e03f970673bbfaf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-44554607989453544761 : Int) * (35259701274869920178978674004319750523753477519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1570982168127064683329757811907155337121499737953444695075273727959 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH3) = N3.frac (-1570982168127064683329757811907155337121499737953444695075273727959) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1570982168127064683329757811907155337121499737953444695075273727959 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4662955849243213021009411574766615237522027772515386958875824107036877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH3)) = N3.frac (4662955849243213021009411574766615237522027772515386958875824107036877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4662955849243213021009411574766615237522027772515386958875824107036877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4662955849243213021009411574766615237522027772515386958875824107036877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH3)) = q11EdgeS005G012082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F00AtanDown ^ 2) 2 3 q11EdgeS005G012082F00AtanH3 q11EdgeS005G012082F00AtanH2 q11EdgeS005G012082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_becb150b3633e635 : q11EdgeS005G012082F00AtanH1 = N3.frac (146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanH1_exact : hsum (-q11EdgeS005G012082F00AtanDown ^ 2) 1 5 = q11EdgeS005G012082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge8 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (-44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F00AtanH1 = N3.frac (146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_becb150b3633e635
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F00AtanH2 = N3.frac (4662955849243213021009411574766615237522027772515386958875824107036877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3ad0b7be95ca3edb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-44554607989453544761 : Int) * (4662955849243213021009411574766615237522027772515386958875824107036877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-207756169935160797666093318873771507623616229295474820741676060765429883575114431797151397 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH2) = N3.frac (-207756169935160797666093318873771507623616229295474820741676060765429883575114431797151397) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-207756169935160797666093318873771507623616229295474820741676060765429883575114431797151397 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH2)) = N3.frac (146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH2)) = q11EdgeS005G012082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F00AtanDown ^ 2) 1 4 q11EdgeS005G012082F00AtanH2 q11EdgeS005G012082F00AtanH1 q11EdgeS005G012082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bd05344060aff5d3 : q11EdgeS005G012082F00AtanH0 = N3.frac (8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanH0_exact : hsum (-q11EdgeS005G012082F00AtanDown ^ 2) 0 6 = q11EdgeS005G012082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge8 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (-44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F00AtanH0 = N3.frac (8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bd05344060aff5d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F00AtanH1 = N3.frac (146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_becb150b3633e635
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-44554607989453544761 : Int) * (146840778371710553554837329813178214493279258438464298272054712627003970193090754045816846683 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-6542433317217792306741619076662864350087011722773158166058098318023042035117137380619061819148199735265614877763 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH1) = N3.frac (-6542433317217792306741619076662864350087011722773158166058098318023042035117137380619061819148199735265614877763) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-6542433317217792306741619076662864350087011722773158166058098318023042035117137380619061819148199735265614877763 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH1)) = N3.frac (8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F00AtanDown ^ 2)) * q11EdgeS005G012082F00AtanH1)) = q11EdgeS005G012082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F00AtanDown ^ 2) 0 5 q11EdgeS005G012082F00AtanH1 q11EdgeS005G012082F00AtanH0 q11EdgeS005G012082F00AtanH1_exact hBridge33
theorem q11EdgeS005G012082F00AtanP0_exact : (q11EdgeS005G012082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G012082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a5c84275ed05e603 : q11EdgeS005G012082F00AtanP1 = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanP1_exact : (q11EdgeS005G012082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G012082F00AtanP1 = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a5c84275ed05e603
  have hBridge2 : q11EdgeS005G012082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge10 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (44554607989453544761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F00AtanP0 * (q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44554607989453544761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (44554607989453544761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F00AtanP0 * (q11EdgeS005G012082F00AtanDown ^ 2)) = q11EdgeS005G012082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00AtanDown ^ 2) 0 q11EdgeS005G012082F00AtanP0 q11EdgeS005G012082F00AtanP1 q11EdgeS005G012082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_46de5dcd91c71e5b : q11EdgeS005G012082F00AtanP2 = N3.frac (1985113093093877642184845094108230547121) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanP2_exact : (q11EdgeS005G012082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G012082F00AtanP2 = N3.frac (1985113093093877642184845094108230547121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_46de5dcd91c71e5b
  have hBridge2 : q11EdgeS005G012082F00AtanP1 = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a5c84275ed05e603
  have hBridge3 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge10 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44554607989453544761 : Int) * (44554607989453544761 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1985113093093877642184845094108230547121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F00AtanP1 * (q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (1985113093093877642184845094108230547121) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1985113093093877642184845094108230547121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1985113093093877642184845094108230547121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F00AtanP1 * (q11EdgeS005G012082F00AtanDown ^ 2)) = q11EdgeS005G012082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00AtanDown ^ 2) 1 q11EdgeS005G012082F00AtanP1 q11EdgeS005G012082F00AtanP2 q11EdgeS005G012082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f2e77325fb19b4a : q11EdgeS005G012082F00AtanP3 = N3.frac (88445935677529319166842616130469994651440487481295893183081) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanP3_exact : (q11EdgeS005G012082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G012082F00AtanP3 = N3.frac (88445935677529319166842616130469994651440487481295893183081) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5f2e77325fb19b4a
  have hBridge2 : q11EdgeS005G012082F00AtanP2 = N3.frac (1985113093093877642184845094108230547121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_46de5dcd91c71e5b
  have hBridge3 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge10 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1985113093093877642184845094108230547121 : Int) * (44554607989453544761 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (88445935677529319166842616130469994651440487481295893183081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F00AtanP2 * (q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (88445935677529319166842616130469994651440487481295893183081) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88445935677529319166842616130469994651440487481295893183081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (88445935677529319166842616130469994651440487481295893183081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F00AtanP2 * (q11EdgeS005G012082F00AtanDown ^ 2)) = q11EdgeS005G012082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00AtanDown ^ 2) 2 q11EdgeS005G012082F00AtanP2 q11EdgeS005G012082F00AtanP3 q11EdgeS005G012082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67eb08a4bec95359 : q11EdgeS005G012082F00AtanP4 = N3.frac (3940673992372742122291023256684317043479366372434059344688219200078111001388641) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanP4_exact : (q11EdgeS005G012082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G012082F00AtanP4 = N3.frac (3940673992372742122291023256684317043479366372434059344688219200078111001388641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_67eb08a4bec95359
  have hBridge2 : q11EdgeS005G012082F00AtanP3 = N3.frac (88445935677529319166842616130469994651440487481295893183081) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5f2e77325fb19b4a
  have hBridge3 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge10 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88445935677529319166842616130469994651440487481295893183081 : Int) * (44554607989453544761 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3940673992372742122291023256684317043479366372434059344688219200078111001388641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F00AtanP3 * (q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (3940673992372742122291023256684317043479366372434059344688219200078111001388641) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3940673992372742122291023256684317043479366372434059344688219200078111001388641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3940673992372742122291023256684317043479366372434059344688219200078111001388641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F00AtanP3 * (q11EdgeS005G012082F00AtanDown ^ 2)) = q11EdgeS005G012082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00AtanDown ^ 2) 3 q11EdgeS005G012082F00AtanP3 q11EdgeS005G012082F00AtanP4 q11EdgeS005G012082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_430ea1ac3f26d988 : q11EdgeS005G012082F00AtanP5 = N3.frac (175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanP5_exact : (q11EdgeS005G012082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G012082F00AtanP5 = N3.frac (175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_430ea1ac3f26d988
  have hBridge2 : q11EdgeS005G012082F00AtanP4 = N3.frac (3940673992372742122291023256684317043479366372434059344688219200078111001388641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_67eb08a4bec95359
  have hBridge3 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge10 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3940673992372742122291023256684317043479366372434059344688219200078111001388641 : Int) * (44554607989453544761 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F00AtanP4 * (q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F00AtanP4 * (q11EdgeS005G012082F00AtanDown ^ 2)) = q11EdgeS005G012082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00AtanDown ^ 2) 4 q11EdgeS005G012082F00AtanP4 q11EdgeS005G012082F00AtanP5 q11EdgeS005G012082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95d9f417be030b49 : q11EdgeS005G012082F00AtanP6 = N3.frac (7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanP6_exact : (q11EdgeS005G012082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G012082F00AtanP6 = N3.frac (7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_95d9f417be030b49
  have hBridge2 : q11EdgeS005G012082F00AtanP5 = N3.frac (175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_430ea1ac3f26d988
  have hBridge3 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6674923819 : Int) * (6674923819 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44554607989453544761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F00AtanDown ^ 2) = (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanDown) := pow_two q11EdgeS005G012082F00AtanDown
  have hBridge10 : (q11EdgeS005G012082F00AtanDown ^ 2) = N3.frac (44554607989453544761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175575184944402373271714050924020984711812967559841565684362878319729828843114172427909230850459801 : Int) * (44554607989453544761 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F00AtanP5 * (q11EdgeS005G012082F00AtanDown ^ 2)) = N3.frac (7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F00AtanP5 * (q11EdgeS005G012082F00AtanDown ^ 2)) = q11EdgeS005G012082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F00AtanDown ^ 2) 5 q11EdgeS005G012082F00AtanP5 q11EdgeS005G012082F00AtanP6 q11EdgeS005G012082F00AtanP5_exact hBridge19
def q11EdgeS005G012082F00AtanSeries : QI := ⟨((13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021 : Rat) / (45045 * 2 ^ 481)), ((13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G012082F00AtanShifted : QI := ⟨((18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893 : Rat) / (4295825958251953125 * 2 ^ 481)), ((18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G012082F00AtanPositive : QI := ⟨((23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893 : Rat) / (4295825958251953125 * 2 ^ 481)), ((23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G012082F00AtanValue : QI := ⟨((966214409107 : Rat) / 1099511627776), ((966214409109 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_805a44cbbaf1881a : q11EdgeS005G012082F00AtanSeries.lo = N3.frac (13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2104cbcea15ba03 : q11EdgeS005G012082F00AtanSeries.hi = N3.frac (13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanSeries_exact : atser q11EdgeS005G012082F00AtanRatio = q11EdgeS005G012082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082F00AtanRatio q11EdgeS005G012082F00AtanDown q11EdgeS005G012082F00AtanUp q11EdgeS005G012082F00AtanH0 q11EdgeS005G012082F00AtanP6 q11EdgeS005G012082F00AtanSeries
    q11EdgeS005G012082F00AtanDown_exact q11EdgeS005G012082F00AtanUp_exact q11EdgeS005G012082F00AtanH0_exact q11EdgeS005G012082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F00AtanDown = N3.frac (6674923819) (137438953472) := by simp only [q11EdgeS005G012082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F00AtanUp = N3.frac (53399390553) (1099511627776) := by simp only [q11EdgeS005G012082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F00AtanH0 = N3.frac (8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bd05344060aff5d3
  have hBridge7 : q11EdgeS005G012082F00AtanP6 = N3.frac (7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_95d9f417be030b49
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (6674923819 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6674923819 : Int) * (8326462417177586313561597855227391202703214781011771074282723435233699732515531957379539176289752721614524789566397 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (55578502316426985637320712247556627200154745529648339663104968998030926176061853049768378871060110487124867654242706017310143 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanH0) = N3.frac (55578502316426985637320712247556627200154745529648339663104968998030926176061853049768378871060110487124867654242706017310143) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6674923819 : Int) * (7822683537873653706295610693696290534731265833785618724263411646865449691579811281302869267246270395793715806184652561 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (52215816675452039736710202074504482842221973077956521362238239631864206834472286061093431424985206803798031045218724891658250459 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanP6) = N3.frac (52215816675452039736710202074504482842221973077956521362238239631864206834472286061093431424985206803798031045218724891658250459) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (52215816675452039736710202074504482842221973077956521362238239631864206834472286061093431424985206803798031045218724891658250459 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (52215816675452039736710202074504482842221973077956521362238239631864206834472286061093431424985206803798031045218724891658250459 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanP6) / (13 : Rat)) = N3.frac (52215816675452039736710202074504482842221973077956521362238239631864206834472286061093431424985206803798031045218724891658250459) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((55578502316426985637320712247556627200154745529648339663104968998030926176061853049768378871060110487124867654242706017310143 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (52215816675452039736710202074504482842221973077956521362238239631864206834472286061093431424985206803798031045218724891658250459 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanH0) - ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanP6) / (13 : Rat))) = N3.frac (13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((55578502316426985637320712247556627200154745529648339663104968998030926176061853049768378871060110487124867654242706017310143 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (52215816675452039736710202074504482842221973077956521362238239631864206834472286061093431424985206803798031045218724891658250459 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13648026938373762322816083650816131892305316505083125336543812367207496445745495565138433270532714712077309773407118976360784437382477089581690403891 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanH0) + ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanP6) / (13 : Rat))) = N3.frac (13648026938373762322816083650816131892305316505083125336543812367207496445745495565138433270532714712077309773407118976360784437382477089581690403891) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((53399390553 : Int) * 137438953472 - (6674923819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082F00AtanUp - q11EdgeS005G012082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13648026938373762322816083650816131892305316505083125336543812367207496445745495565138433270532714712077309773407118976360784437382477089581690403891 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanH0) + ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F00AtanUp - q11EdgeS005G012082F00AtanDown)) = N3.frac (13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082F00AtanSeries.lo = N3.frac (13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_805a44cbbaf1881a
  have hBridge52 : q11EdgeS005G012082F00AtanSeries.hi = N3.frac (13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b2104cbcea15ba03
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanH0) - ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanP6) / (13 : Rat))) = q11EdgeS005G012082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanH0) + ((q11EdgeS005G012082F00AtanDown * q11EdgeS005G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F00AtanUp - q11EdgeS005G012082F00AtanDown)) = q11EdgeS005G012082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_488deefcc715dd70 : q11EdgeS005G012082F00AtanShifted.lo = N3.frac (18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a7f8e82a0f93f47 : q11EdgeS005G012082F00AtanShifted.hi = N3.frac (18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanShifted_exact : atanS q11EdgeS005G012082F00AtanReduced = q11EdgeS005G012082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082F00AtanReduced q11EdgeS005G012082F00AtanRatio q11EdgeS005G012082F00AtanIndex q11EdgeS005G012082F00AtanSeries q11EdgeS005G012082F00AtanShifted
    q11EdgeS005G012082F00AtanIndex_exact q11EdgeS005G012082F00AtanRatio_exact q11EdgeS005G012082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F00AtanSeries.lo = N3.frac (13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_805a44cbbaf1881a
  have hBridge9 : q11EdgeS005G012082F00AtanSeries.hi = N3.frac (13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b2104cbcea15ba03
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (13648026938373761960960474089933496516903616128767059239945538936968803405434494916319479907639772308699829998259635826040429294016713590390014723021 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G012082F00AtanSeries.lo) = N3.frac (18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (13648026938629547091065268122572337290167153725785936079451314258030775555293088508365527094409498117385133834428092005936989593515415106225135303731 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G012082F00AtanSeries.hi) = N3.frac (18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082F00AtanShifted.lo = N3.frac (18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_488deefcc715dd70
  have hBridge21 : q11EdgeS005G012082F00AtanShifted.hi = N3.frac (18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a7f8e82a0f93f47
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G012082F00AtanSeries.lo) = q11EdgeS005G012082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G012082F00AtanSeries.hi) = q11EdgeS005G012082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_33e4dbee14953882 : q11EdgeS005G012082F00AtanPositive.lo = N3.frac (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4ba91b4602c60a9 : q11EdgeS005G012082F00AtanPositive.hi = N3.frac (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F00AtanPositive_exact : atanP q11EdgeS005G012082F00AtanMagnitude = q11EdgeS005G012082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082F00AtanMagnitude q11EdgeS005G012082F00AtanReduced q11EdgeS005G012082F00AtanShifted q11EdgeS005G012082F00AtanPositive
    q11EdgeS005G012082F00AtanReduced_exact q11EdgeS005G012082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F00AtanMagnitude = N3.frac (1078903369090923032061) (894145147412500000000) := by simp only [q11EdgeS005G012082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 894145147412500000000 < (1078903369090923032061 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G012082F00AtanShifted.lo = N3.frac (18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_488deefcc715dd70
  have hBridge24 : q11EdgeS005G012082F00AtanShifted.hi = N3.frac (18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a7f8e82a0f93f47
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (18560905659927364779341029686729936228042121262579245722832196456092662476295503353191992475957022135223049826330153586224373662580268303761840524277200811662911427 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F00AtanShifted.hi) = N3.frac (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (18560905659902971208404251393164490469853043342480851024499346330995897015247425288985039720341787903903437112230894574805234839288162720714758434963794145706104893 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F00AtanShifted.lo) = N3.frac (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G012082F00AtanPositive.lo = N3.frac (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_33e4dbee14953882
  have hBridge46 : q11EdgeS005G012082F00AtanPositive.hi = N3.frac (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f4ba91b4602c60a9
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F00AtanShifted.hi) = q11EdgeS005G012082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F00AtanShifted.lo) = q11EdgeS005G012082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G012082F00AtanValue_exact : atanI q11EdgeS005G012082F00AtanArgument = q11EdgeS005G012082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082F00AtanArgument q11EdgeS005G012082F00AtanMagnitude q11EdgeS005G012082F00AtanPositive q11EdgeS005G012082F00AtanValue
    q11EdgeS005G012082F00AtanMagnitude_exact q11EdgeS005G012082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F00AtanArgument = N3.frac (1078903369090923032061) (894145147412500000000) := by simp only [q11EdgeS005G012082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (1078903369090923032061 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F00AtanPositive.lo = N3.frac (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_33e4dbee14953882
  have hBridge10 : q11EdgeS005G012082F00AtanPositive.hi = N3.frac (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f4ba91b4602c60a9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (966214409107 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18184875073656916110059067582303518768734246940906585604838558676754954855694029307850858299468858593268175014908189378171417190779706368309690010653690956211027968 rfl
  have hInt13 : (23569386359465611819802280159138195254177480220235671672408034827645108158656493650559985328719926430182199467355790070395244925029847225129022121905548900040824893 : Int) * 1099511627776 < ((966214409107 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8636101841508769555564415544533863784832800814591084662352512880542726948035284038691345300936833667644606531181700401553744183211981561153093989346309043788972031 rfl
  have hBridge14 : (rdn q11EdgeS005G012082F00AtanPositive.lo) = N3.frac (966214409107) 1099511627776 := root129_rdn_cert (966214409107 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((966214409109 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18184913193907537120484147363717812020652823845488070800247162151199568100360729683592134045523563434357327508573889682992431961952987828035091046758311186527158271 rfl
  have hInt17 : (23569386359490005390873163337279469440694675555968253283508720191519361971040527072553426493353807228234523199457077543118947656052402257074730018088914005644945347 : Int) * 1099511627776 ≤ (966214409109 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8636063721258148545139335763119570532914223910009599466943909406098113703368583662950069554882128826555454037516000096732729412038700101427692953241688813472841728 rfl
  have hBridge18 : (rup q11EdgeS005G012082F00AtanPositive.hi) = N3.frac (966214409109) 1099511627776 := root129_rup_cert (966214409109 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082F00AtanValue.lo = N3.frac (966214409107) (1099511627776) := by simp only [q11EdgeS005G012082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082F00AtanValue.hi = N3.frac (966214409109) (1099511627776) := by simp only [q11EdgeS005G012082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (966214409107 : Int) * 1099511627776 = (966214409107 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082F00AtanPositive.lo) = q11EdgeS005G012082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (966214409109 : Int) * 1099511627776 = (966214409109 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082F00AtanPositive.hi) = q11EdgeS005G012082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082F00 : EV := ⟨⟨((427377761031 : Rat) / 1099511627776), ((427377761047 : Rat) / 1099511627776)⟩, ⟨((9621848533 : Rat) / 17179869184), ((1231596612243 : Rat) / 2199023255552)⟩, ⟨((966214409107 : Rat) / 1099511627776), ((966214409109 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082F00AtU_exact : edge q11EdgeS005G012082F00U q11EdgeS005G012082Y = q11EdgeS005G012082F00 := by
  refine q11Edge082_exact q11EdgeS005G012082F00U q11EdgeS005G012082Y q11EdgeS005G012082F00LogArgument q11EdgeS005G012082F00AtanArgument q11EdgeS005G012082F00LogValue q11EdgeS005G012082F00AtanValue q11EdgeS005G012082F00
    q11EdgeS005G012082F00LogArgument_exact q11EdgeS005G012082F00AtanArgument_exact q11EdgeS005G012082F00LogValue_exact q11EdgeS005G012082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F00U = N3.frac (1078903369090923032061) (800359831592118445000) := by simp only [q11EdgeS005G012082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (1078903369090923032061 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082F00LogValue.lo = N3.frac (9621848533) (8589934592) := by simp only [q11EdgeS005G012082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082F00LogValue.hi = N3.frac (1231596612243) (1099511627776) := by simp only [q11EdgeS005G012082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (9621848533 : Int) * (17179869184 : Int) = (9621848533 : Int) * 2 * 8589934592 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.lo) = N3.frac (9621848533) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1231596612243 : Int) * (2199023255552 : Int) = (1231596612243 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.hi) = N3.frac (1231596612243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082F00AtanValue.lo = N3.frac (966214409107) (1099511627776) := by simp only [q11EdgeS005G012082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082F00AtanValue.hi = N3.frac (966214409109) (1099511627776) := by simp only [q11EdgeS005G012082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((9621848533 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-7558020651 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.lo) - (1 : Rat)) = N3.frac (-7558020651) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (13750077206880865330533498880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1078903369090923032061 : Int) * (-7558020651 : Int) * (13750077206880865330533498880000 : Int) = (-8154373944022671372968573091711 : Int) * 800359831592118445000 * 17179869184 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.lo) - (1 : Rat))) = N3.frac (-8154373944022671372968573091711) (13750077206880865330533498880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (966214409107 : Int) * (5500030882752346132213399552 : Int) = (5399599532894125609285234375 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082F00AtanValue.lo) = N3.frac (5399599532894125609285234375) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13750077206880865330533498880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13750077206880865330533498880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-8154373944022671372968573091711 : Int) * 5500030882752346132213399552 + (5399599532894125609285234375 : Int) * 13750077206880865330533498880000) * (13750077206880865330533498880000 : Int) = (5344624888212642650244512845789 : Int) * 13750077206880865330533498880000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F00AtanValue.lo)) = N3.frac (5344624888212642650244512845789) (13750077206880865330533498880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1231596612243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-967426643309 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.hi) - (1 : Rat)) = N3.frac (-967426643309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1078903369090923032061 : Int) * (-967426643309 : Int) * (1760009882480750762308287856640000 : Int) = (-1043759864814402771727249818129849 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.hi) - (1 : Rat))) = N3.frac (-1043759864814402771727249818129849) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (966214409109 : Int) * (5500030882752346132213399552 : Int) = (5399599532905302423627890625 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082F00AtanValue.hi) = N3.frac (5399599532905302423627890625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1043759864814402771727249818129849 : Int) * 5500030882752346132213399552 + (5399599532905302423627890625 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (684111985715294003833675181870151 : Int) * 1760009882480750762308287856640000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F00AtanValue.hi)) = N3.frac (684111985715294003833675181870151) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13750077206880865330533498880000 : Nat) := by decide +kernel
  have hInt79 : (427377761031 : Int) * 13750077206880865330533498880000 ≤ (5344624888212642650244512845789 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5344624888212642650244512845789 : Int) * 1099511627776 < ((427377761031 : Int)+1) * 13750077206880865330533498880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F00AtanValue.lo))) = N3.frac (427377761031) 1099511627776 := root129_rdn_cert (427377761031 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt83 : ((427377761047 : Int)-1) * 1760009882480750762308287856640000 < (684111985715294003833675181870151 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (684111985715294003833675181870151 : Int) * 1099511627776 ≤ (427377761047 : Int) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F00AtanValue.hi))) = N3.frac (427377761047) 1099511627776 := root129_rup_cert (427377761047 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082F00.g.lo = N3.frac (427377761031) (1099511627776) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (427377761031 : Int) * 1099511627776 = (427377761031 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F00AtanValue.lo))) = q11EdgeS005G012082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082F00.g.hi = N3.frac (427377761047) (1099511627776) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (427377761047 : Int) * 1099511627776 = (427377761047 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F00AtanValue.hi))) = q11EdgeS005G012082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082F00.l.lo = N3.frac (9621848533) (17179869184) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (9621848533 : Int) * 17179869184 = (9621848533 : Int) * 17179869184 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.lo) = q11EdgeS005G012082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082F00.l.hi = N3.frac (1231596612243) (2199023255552) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1231596612243 : Int) * 2199023255552 = (1231596612243 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F00LogValue.hi) = q11EdgeS005G012082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082F00.a.lo = N3.frac (966214409107) (1099511627776) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (966214409107 : Int) * 1099511627776 = (966214409107 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082F00AtanValue.lo = q11EdgeS005G012082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082F00.a.hi = N3.frac (966214409109) (1099511627776) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (966214409109 : Int) * 1099511627776 = (966214409109 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082F00AtanValue.hi = q11EdgeS005G012082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082F00_exact : edge (q11EdgeS005G012082X + frequencyEdge 0) q11EdgeS005G012082Y = q11EdgeS005G012082F00 := by
  rw [q11EdgeS005G012082F00U_exact]
  exact q11EdgeS005G012082F00AtU_exact

end Li2Lean.P0.Q11Data
end
