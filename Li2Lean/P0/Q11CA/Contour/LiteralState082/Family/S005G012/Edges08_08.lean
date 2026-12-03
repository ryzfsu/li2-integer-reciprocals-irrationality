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

def q11EdgeS005G012082P08U : Rat := ((-321726336195284246689 : Rat) / 800359831592118445000)
def q11EdgeS005G012082P08LogArgument : Rat := ((903003380042962421814836390012890207462721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082P08AtanArgument : Rat := ((-321726336195284246689 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082P08U_exact : q11EdgeS005G012082X - pinnedEdge 8 = q11EdgeS005G012082P08U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (40 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (-321726336195284246689 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 8) = N3.frac (-321726336195284246689) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P08U = N3.frac (-321726336195284246689) (800359831592118445000) := by simp only [q11EdgeS005G012082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-321726336195284246689 : Int) * 800359831592118445000 = (-321726336195284246689 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 8) = q11EdgeS005G012082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P08LogArgument_exact : q11EdgeS005G012082P08U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P08LogArgument := by
  have hBridge1 : q11EdgeS005G012082P08U = N3.frac (-321726336195284246689) (800359831592118445000) := by simp only [q11EdgeS005G012082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-321726336195284246689 : Int) * (-321726336195284246689 : Int) * (640575860026164198494969842909218025000000 : Int) = (103507835401641066369680140012890207462721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P08U * q11EdgeS005G012082P08U) = N3.frac (103507835401641066369680140012890207462721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08U ^ 2) = (q11EdgeS005G012082P08U * q11EdgeS005G012082P08U) := pow_two q11EdgeS005G012082P08U
  have hBridge8 : (q11EdgeS005G012082P08U ^ 2) = N3.frac (103507835401641066369680140012890207462721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((103507835401641066369680140012890207462721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (903003380042962421814836390012890207462721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P08U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (903003380042962421814836390012890207462721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P08LogArgument = N3.frac (903003380042962421814836390012890207462721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (903003380042962421814836390012890207462721 : Int) * 640575860026164198494969842909218025000000 = (903003380042962421814836390012890207462721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P08U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P08AtanArgument_exact : q11EdgeS005G012082P08U / q11EdgeS005G012082Y = q11EdgeS005G012082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P08U = N3.frac (-321726336195284246689) (800359831592118445000) := by simp only [q11EdgeS005G012082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-321726336195284246689 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (-321726336195284246689 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P08U / q11EdgeS005G012082Y) = N3.frac (-321726336195284246689) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P08AtanArgument = N3.frac (-321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-321726336195284246689 : Int) * 894145147412500000000 = (-321726336195284246689 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P08U / q11EdgeS005G012082Y) = q11EdgeS005G012082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P08LogK : Int := 1
def q11EdgeS005G012082P08LogDown : Rat := ((48436042973 : Rat) / 68719476736)
def q11EdgeS005G012082P08LogUp : Rat := ((774976687569 : Rat) / 1099511627776)
def q11EdgeS005G012082P08LogY : Rat := ((-20283433763 : Rat) / 117155519709)
theorem q11EdgeS005G012082P08LogK_exact : logRed q11EdgeS005G012082P08LogArgument = q11EdgeS005G012082P08LogK := by
  have hBridge1 : q11EdgeS005G012082P08LogArgument = N3.frac (903003380042962421814836390012890207462721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (99070711950629646179802017952967670047681 : Int) * 903003380042962421814836390012890207462721 + (-139657444710806392610815210290503916621604 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P08LogArgument.num = (903003380042962421814836390012890207462721 : Int) ∧ q11EdgeS005G012082P08LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (99070711950629646179802017952967670047681) (-139657444710806392610815210290503916621604) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 903003380042962421814836390012890207462721 := by decide +kernel
  have hInt6 : (903003380042962421814836390012890207462721 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 903003380042962421814836390012890207462721 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (903003380042962421814836390012890207462721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (903003380042962421814836390012890207462721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P08LogArgument / pow2z (1 : Int)) = N3.frac (903003380042962421814836390012890207462721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (903003380042962421814836390012890207462721 : Int) * 3 ≤ (4 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1281151720052328396989939685818436050000000 ≤ (903003380042962421814836390012890207462721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 903003380042962421814836390012890207462721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G012082P08LogDown_exact : rdn (q11EdgeS005G012082P08LogArgument / pow2z q11EdgeS005G012082P08LogK) = q11EdgeS005G012082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogArgument = N3.frac (903003380042962421814836390012890207462721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (903003380042962421814836390012890207462721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (903003380042962421814836390012890207462721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P08LogArgument / pow2z q11EdgeS005G012082P08LogK) = N3.frac (903003380042962421814836390012890207462721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : (774976687568 : Int) * 1281151720052328396989939685818436050000000 ≤ (903003380042962421814836390012890207462721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (903003380042962421814836390012890207462721 : Int) * 1099511627776 < ((774976687568 : Int)+1) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P08LogArgument / pow2z q11EdgeS005G012082P08LogK)) = N3.frac (774976687568) 1099511627776 := root129_rdn_cert (774976687568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P08LogDown = N3.frac (48436042973) (68719476736) := by simp only [q11EdgeS005G012082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (774976687568 : Int) * 68719476736 = (48436042973 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P08LogArgument / pow2z q11EdgeS005G012082P08LogK)) = q11EdgeS005G012082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P08LogUp_exact : rup (q11EdgeS005G012082P08LogArgument / pow2z q11EdgeS005G012082P08LogK) = q11EdgeS005G012082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogArgument = N3.frac (903003380042962421814836390012890207462721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (903003380042962421814836390012890207462721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (903003380042962421814836390012890207462721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P08LogArgument / pow2z q11EdgeS005G012082P08LogK) = N3.frac (903003380042962421814836390012890207462721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : ((774976687569 : Int)-1) * 1281151720052328396989939685818436050000000 < (903003380042962421814836390012890207462721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (903003380042962421814836390012890207462721 : Int) * 1099511627776 ≤ (774976687569 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P08LogArgument / pow2z q11EdgeS005G012082P08LogK)) = N3.frac (774976687569) 1099511627776 := root129_rup_cert (774976687569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P08LogUp = N3.frac (774976687569) (1099511627776) := by simp only [q11EdgeS005G012082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (774976687569 : Int) * 1099511627776 = (774976687569 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P08LogArgument / pow2z q11EdgeS005G012082P08LogK)) = q11EdgeS005G012082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P08LogY_exact : logCoordinate q11EdgeS005G012082P08LogDown = q11EdgeS005G012082P08LogY := by
  have hBridge1 : q11EdgeS005G012082P08LogDown = N3.frac (48436042973) (68719476736) := by simp only [q11EdgeS005G012082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((48436042973 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-20283433763 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P08LogDown - (1 : Rat)) = N3.frac (-20283433763) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((48436042973 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (117155519709 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P08LogDown + (1 : Rat)) = N3.frac (117155519709) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-20283433763 : Int) * 68719476736 * (117155519709 : Int) = (-20283433763 : Int) * 68719476736 * (117155519709 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P08LogDown - (1 : Rat)) / (q11EdgeS005G012082P08LogDown + (1 : Rat))) = N3.frac (-20283433763) (117155519709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P08LogDown = ((q11EdgeS005G012082P08LogDown - (1 : Rat)) / (q11EdgeS005G012082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P08LogDown = N3.frac (-20283433763) (117155519709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-20283433763 : Int) * 117155519709 = (-20283433763 : Int) * 117155519709 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P08LogDown = q11EdgeS005G012082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P08LogH0 : Rat := ((63148603982951685922090813786979065244420903716518205545151371942542517117413319362286882751431297251597735040164 : Rat) / 62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795)
def q11EdgeS005G012082P08LogH1 : Rat := ((1546072221951721956310535669694936332234404006041913512617992548842628713380700272714535801 : Rat) / 4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195)
def q11EdgeS005G012082P08LogH2 : Rat := ((67820933452084899129618266305122565179720020216009385278979507539744 : Rat) / 331830273008808682930322268309892940042680186719190726125845690732595)
def q11EdgeS005G012082P08LogH3 : Rat := ((707251488011376530222192389921626258097776205 : Rat) / 4835267330119786172521386133345490617103255199)
def q11EdgeS005G012082P08LogH4 : Rat := ((5728975294374327294556 : Rat) / 50326524593714920630497)
def q11EdgeS005G012082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P08LogP1 : Rat := ((411417685218008340169 : Rat) / 13725415798285887444681)
def q11EdgeS005G012082P08LogP2 : Rat := ((169264511710144198293572613913242418948561 : Rat) / 188387038835835824903430628571902231835191761)
def q11EdgeS005G012082P08LogP3 : Rat := ((69638413597343992325567395505211954587917756225183297801046809 : Rat) / 2585690439029678048807705986830334597735170286123564099681914473241)
def q11EdgeS005G012082P08LogP4 : Rat := ((28650474924473542431601988244054529946121861644807405498507246486805007420763970721 : Rat) / 35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121)
def q11EdgeS005G012082P08LogP5 : Rat := ((11787312073823497154296993466435271392923210002076487096840849015734588013265449993200081927802924191849 : Rat) / 487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401)
def q11EdgeS005G012082P08LogP6 : Rat := ((4849508648354744638093230662500106990507783571471391139742746910852671832323455623700687555159438405036140645574536209082481 : Rat) / 6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081)
theorem q11EdgeS005G012082P08LogH6_exact : hsum (q11EdgeS005G012082P08LogY ^ 2) 6 0 = q11EdgeS005G012082P08LogH6 := by
  have hBridge1 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge8 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P08LogH5_exact : hsum (q11EdgeS005G012082P08LogY ^ 2) 5 1 = q11EdgeS005G012082P08LogH5 := by
  have hBridge1 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge8 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (411417685218008340169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13725415798285887444681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH6)) = q11EdgeS005G012082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 5 0 q11EdgeS005G012082P08LogH6 q11EdgeS005G012082P08LogH5 q11EdgeS005G012082P08LogH6_exact hBridge32
theorem q11EdgeS005G012082P08LogH4_exact : hsum (q11EdgeS005G012082P08LogY ^ 2) 4 2 = q11EdgeS005G012082P08LogH4 := by
  have hBridge1 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge8 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogH4 = N3.frac (5728975294374327294556) (50326524593714920630497) := by simp only [q11EdgeS005G012082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (150979573781144761891491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (411417685218008340169 : Int) * (1 : Int) * (150979573781144761891491 : Int) = (411417685218008340169 : Int) * 13725415798285887444681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH5) = N3.frac (411417685218008340169) (150979573781144761891491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (150979573781144761891491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50326524593714920630497 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 150979573781144761891491 + (411417685218008340169 : Int) * 9) * (50326524593714920630497 : Int) = (5728975294374327294556 : Int) * 9 * 150979573781144761891491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH5)) = N3.frac (5728975294374327294556) (50326524593714920630497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50326524593714920630497 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50326524593714920630497 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5728975294374327294556 : Int) * 50326524593714920630497 = (5728975294374327294556 : Int) * 50326524593714920630497 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH5)) = q11EdgeS005G012082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 4 1 q11EdgeS005G012082P08LogH5 q11EdgeS005G012082P08LogH4 q11EdgeS005G012082P08LogH5_exact hBridge32
theorem q11EdgeS005G012082P08LogH3_exact : hsum (q11EdgeS005G012082P08LogY ^ 2) 3 3 = q11EdgeS005G012082P08LogH3 := by
  have hBridge1 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge8 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogH3 = N3.frac (707251488011376530222192389921626258097776205) (4835267330119786172521386133345490617103255199) := by simp only [q11EdgeS005G012082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P08LogH4 = N3.frac (5728975294374327294556) (50326524593714920630497) := by simp only [q11EdgeS005G012082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50326524593714920630497 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (690752475731398024645912304763641516729036457 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (411417685218008340169 : Int) * (5728975294374327294556 : Int) * (690752475731398024645912304763641516729036457 : Int) = (2357001754282643653754297879712105909819964 : Int) * 13725415798285887444681 * 50326524593714920630497 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH4) = N3.frac (2357001754282643653754297879712105909819964) (690752475731398024645912304763641516729036457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (690752475731398024645912304763641516729036457 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4835267330119786172521386133345490617103255199 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 690752475731398024645912304763641516729036457 + (2357001754282643653754297879712105909819964 : Int) * 7) * (4835267330119786172521386133345490617103255199 : Int) = (707251488011376530222192389921626258097776205 : Int) * 7 * 690752475731398024645912304763641516729036457 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH4)) = N3.frac (707251488011376530222192389921626258097776205) (4835267330119786172521386133345490617103255199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4835267330119786172521386133345490617103255199 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4835267330119786172521386133345490617103255199 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (707251488011376530222192389921626258097776205 : Int) * 4835267330119786172521386133345490617103255199 = (707251488011376530222192389921626258097776205 : Int) * 4835267330119786172521386133345490617103255199 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH4)) = q11EdgeS005G012082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 3 2 q11EdgeS005G012082P08LogH4 q11EdgeS005G012082P08LogH3 q11EdgeS005G012082P08LogH4_exact hBridge32
theorem q11EdgeS005G012082P08LogH2_exact : hsum (q11EdgeS005G012082P08LogY ^ 2) 2 4 = q11EdgeS005G012082P08LogH2 := by
  have hBridge1 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge8 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogH2 = N3.frac (67820933452084899129618266305122565179720020216009385278979507539744) (331830273008808682930322268309892940042680186719190726125845690732595) := by simp only [q11EdgeS005G012082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P08LogH3 = N3.frac (707251488011376530222192389921626258097776205) (4835267330119786172521386133345490617103255199) := by simp only [q11EdgeS005G012082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4835267330119786172521386133345490617103255199 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66366054601761736586064453661978588008536037343838145225169138146519 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (411417685218008340169 : Int) * (707251488011376530222192389921626258097776205 : Int) * (66366054601761736586064453661978588008536037343838145225169138146519 : Int) = (290975770064632508710762528628795434236796574434248010762073878645 : Int) * 13725415798285887444681 * 4835267330119786172521386133345490617103255199 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH3) = N3.frac (290975770064632508710762528628795434236796574434248010762073878645) (66366054601761736586064453661978588008536037343838145225169138146519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66366054601761736586064453661978588008536037343838145225169138146519 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (331830273008808682930322268309892940042680186719190726125845690732595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66366054601761736586064453661978588008536037343838145225169138146519 + (290975770064632508710762528628795434236796574434248010762073878645 : Int) * 5) * (331830273008808682930322268309892940042680186719190726125845690732595 : Int) = (67820933452084899129618266305122565179720020216009385278979507539744 : Int) * 5 * 66366054601761736586064453661978588008536037343838145225169138146519 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH3)) = N3.frac (67820933452084899129618266305122565179720020216009385278979507539744) (331830273008808682930322268309892940042680186719190726125845690732595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331830273008808682930322268309892940042680186719190726125845690732595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (331830273008808682930322268309892940042680186719190726125845690732595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67820933452084899129618266305122565179720020216009385278979507539744 : Int) * 331830273008808682930322268309892940042680186719190726125845690732595 = (67820933452084899129618266305122565179720020216009385278979507539744 : Int) * 331830273008808682930322268309892940042680186719190726125845690732595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH3)) = q11EdgeS005G012082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 2 3 q11EdgeS005G012082P08LogH3 q11EdgeS005G012082P08LogH2 q11EdgeS005G012082P08LogH3_exact hBridge32
theorem q11EdgeS005G012082P08LogH1_exact : hsum (q11EdgeS005G012082P08LogY ^ 2) 1 5 = q11EdgeS005G012082P08LogH1 := by
  have hBridge1 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge8 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogH1 = N3.frac (1546072221951721956310535669694936332234404006041913512617992548842628713380700272714535801) (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195) := by simp only [q11EdgeS005G012082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P08LogH2 = N3.frac (67820933452084899129618266305122565179720020216009385278979507539744) (331830273008808682930322268309892940042680186719190726125845690732595) := by simp only [q11EdgeS005G012082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (331830273008808682930322268309892940042680186719190726125845690732595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (411417685218008340169 : Int) * (67820933452084899129618266305122565179720020216009385278979507539744 : Int) * (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 : Int) = (27902731450181356753967298208684900431265210602362058017182159080037867417544610239176736 : Int) * 13725415798285887444681 * 331830273008808682930322268309892940042680186719190726125845690732595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH2) = N3.frac (27902731450181356753967298208684900431265210602362058017182159080037867417544610239176736) (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 + (27902731450181356753967298208684900431265210602362058017182159080037867417544610239176736 : Int) * 3) * (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 : Int) = (1546072221951721956310535669694936332234404006041913512617992548842628713380700272714535801 : Int) * 3 * 4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH2)) = N3.frac (1546072221951721956310535669694936332234404006041913512617992548842628713380700272714535801) (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1546072221951721956310535669694936332234404006041913512617992548842628713380700272714535801 : Int) * 4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 = (1546072221951721956310535669694936332234404006041913512617992548842628713380700272714535801 : Int) * 4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH2)) = q11EdgeS005G012082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 1 4 q11EdgeS005G012082P08LogH2 q11EdgeS005G012082P08LogH1 q11EdgeS005G012082P08LogH2_exact hBridge32
theorem q11EdgeS005G012082P08LogH0_exact : hsum (q11EdgeS005G012082P08LogY ^ 2) 0 6 = q11EdgeS005G012082P08LogH0 := by
  have hBridge1 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge8 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P08LogH0 = N3.frac (63148603982951685922090813786979065244420903716518205545151371942542517117413319362286882751431297251597735040164) (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795) := by simp only [q11EdgeS005G012082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P08LogH1 = N3.frac (1546072221951721956310535669694936332234404006041913512617992548842628713380700272714535801) (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195) := by simp only [q11EdgeS005G012082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (411417685218008340169 : Int) * (1546072221951721956310535669694936332234404006041913512617992548842628713380700272714535801 : Int) * (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 : Int) = (636081454735240267918044395682468778507731277895045218725674596122584727911607377673949492150422274935336890369 : Int) * 13725415798285887444681 * 4554508471504621798669705114458754295409416386318654363802431169287772537889466987426077195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH1) = N3.frac (636081454735240267918044395682468778507731277895045218725674596122584727911607377673949492150422274935336890369) (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 + (636081454735240267918044395682468778507731277895045218725674596122584727911607377673949492150422274935336890369 : Int) * 1) * (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 : Int) = (63148603982951685922090813786979065244420903716518205545151371942542517117413319362286882751431297251597735040164 : Int) * 1 * 62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH1)) = N3.frac (63148603982951685922090813786979065244420903716518205545151371942542517117413319362286882751431297251597735040164) (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63148603982951685922090813786979065244420903716518205545151371942542517117413319362286882751431297251597735040164 : Int) * 62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 = (63148603982951685922090813786979065244420903716518205545151371942542517117413319362286882751431297251597735040164 : Int) * 62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P08LogY ^ 2) * q11EdgeS005G012082P08LogH1)) = q11EdgeS005G012082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 0 5 q11EdgeS005G012082P08LogH1 q11EdgeS005G012082P08LogH0 q11EdgeS005G012082P08LogH1_exact hBridge32
theorem q11EdgeS005G012082P08LogP0_exact : (q11EdgeS005G012082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P08LogP0 := by
  have hBridge1 : q11EdgeS005G012082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P08LogP1_exact : (q11EdgeS005G012082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P08LogP1 := by
  have hBridge1 : q11EdgeS005G012082P08LogP1 = N3.frac (411417685218008340169) (13725415798285887444681) := by simp only [q11EdgeS005G012082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge10 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (411417685218008340169 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 1 * 13725415798285887444681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P08LogP0 * (q11EdgeS005G012082P08LogY ^ 2)) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (411417685218008340169 : Int) * 13725415798285887444681 = (411417685218008340169 : Int) * 13725415798285887444681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P08LogP0 * (q11EdgeS005G012082P08LogY ^ 2)) = q11EdgeS005G012082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 0 q11EdgeS005G012082P08LogP0 q11EdgeS005G012082P08LogP1 q11EdgeS005G012082P08LogP0_exact hBridge19
theorem q11EdgeS005G012082P08LogP2_exact : (q11EdgeS005G012082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P08LogP2 := by
  have hBridge1 : q11EdgeS005G012082P08LogP2 = N3.frac (169264511710144198293572613913242418948561) (188387038835835824903430628571902231835191761) := by simp only [q11EdgeS005G012082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P08LogP1 = N3.frac (411417685218008340169) (13725415798285887444681) := by simp only [q11EdgeS005G012082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge10 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge9.trans hBridge8
  have hInt11 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (188387038835835824903430628571902231835191761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (411417685218008340169 : Int) * (411417685218008340169 : Int) * (188387038835835824903430628571902231835191761 : Int) = (169264511710144198293572613913242418948561 : Int) * 13725415798285887444681 * 13725415798285887444681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P08LogP1 * (q11EdgeS005G012082P08LogY ^ 2)) = N3.frac (169264511710144198293572613913242418948561) (188387038835835824903430628571902231835191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188387038835835824903430628571902231835191761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (188387038835835824903430628571902231835191761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (169264511710144198293572613913242418948561 : Int) * 188387038835835824903430628571902231835191761 = (169264511710144198293572613913242418948561 : Int) * 188387038835835824903430628571902231835191761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P08LogP1 * (q11EdgeS005G012082P08LogY ^ 2)) = q11EdgeS005G012082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 1 q11EdgeS005G012082P08LogP1 q11EdgeS005G012082P08LogP2 q11EdgeS005G012082P08LogP1_exact hBridge19
theorem q11EdgeS005G012082P08LogP3_exact : (q11EdgeS005G012082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P08LogP3 := by
  have hBridge1 : q11EdgeS005G012082P08LogP3 = N3.frac (69638413597343992325567395505211954587917756225183297801046809) (2585690439029678048807705986830334597735170286123564099681914473241) := by simp only [q11EdgeS005G012082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P08LogP2 = N3.frac (169264511710144198293572613913242418948561) (188387038835835824903430628571902231835191761) := by simp only [q11EdgeS005G012082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge10 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge9.trans hBridge8
  have hInt11 : (188387038835835824903430628571902231835191761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2585690439029678048807705986830334597735170286123564099681914473241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (169264511710144198293572613913242418948561 : Int) * (411417685218008340169 : Int) * (2585690439029678048807705986830334597735170286123564099681914473241 : Int) = (69638413597343992325567395505211954587917756225183297801046809 : Int) * 188387038835835824903430628571902231835191761 * 13725415798285887444681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P08LogP2 * (q11EdgeS005G012082P08LogY ^ 2)) = N3.frac (69638413597343992325567395505211954587917756225183297801046809) (2585690439029678048807705986830334597735170286123564099681914473241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2585690439029678048807705986830334597735170286123564099681914473241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2585690439029678048807705986830334597735170286123564099681914473241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69638413597343992325567395505211954587917756225183297801046809 : Int) * 2585690439029678048807705986830334597735170286123564099681914473241 = (69638413597343992325567395505211954587917756225183297801046809 : Int) * 2585690439029678048807705986830334597735170286123564099681914473241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P08LogP2 * (q11EdgeS005G012082P08LogY ^ 2)) = q11EdgeS005G012082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 2 q11EdgeS005G012082P08LogP2 q11EdgeS005G012082P08LogP3 q11EdgeS005G012082P08LogP2_exact hBridge19
theorem q11EdgeS005G012082P08LogP4_exact : (q11EdgeS005G012082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P08LogP4 := by
  have hBridge1 : q11EdgeS005G012082P08LogP4 = N3.frac (28650474924473542431601988244054529946121861644807405498507246486805007420763970721) (35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121) := by simp only [q11EdgeS005G012082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P08LogP3 = N3.frac (69638413597343992325567395505211954587917756225183297801046809) (2585690439029678048807705986830334597735170286123564099681914473241) := by simp only [q11EdgeS005G012082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge10 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge9.trans hBridge8
  have hInt11 : (2585690439029678048807705986830334597735170286123564099681914473241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69638413597343992325567395505211954587917756225183297801046809 : Int) * (411417685218008340169 : Int) * (35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121 : Int) = (28650474924473542431601988244054529946121861644807405498507246486805007420763970721 : Int) * 2585690439029678048807705986830334597735170286123564099681914473241 * 13725415798285887444681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P08LogP3 * (q11EdgeS005G012082P08LogY ^ 2)) = N3.frac (28650474924473542431601988244054529946121861644807405498507246486805007420763970721) (35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28650474924473542431601988244054529946121861644807405498507246486805007420763970721 : Int) * 35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121 = (28650474924473542431601988244054529946121861644807405498507246486805007420763970721 : Int) * 35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P08LogP3 * (q11EdgeS005G012082P08LogY ^ 2)) = q11EdgeS005G012082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 3 q11EdgeS005G012082P08LogP3 q11EdgeS005G012082P08LogP4 q11EdgeS005G012082P08LogP3_exact hBridge19
theorem q11EdgeS005G012082P08LogP5_exact : (q11EdgeS005G012082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P08LogP5 := by
  have hBridge1 : q11EdgeS005G012082P08LogP5 = N3.frac (11787312073823497154296993466435271392923210002076487096840849015734588013265449993200081927802924191849) (487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401) := by simp only [q11EdgeS005G012082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P08LogP4 = N3.frac (28650474924473542431601988244054529946121861644807405498507246486805007420763970721) (35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121) := by simp only [q11EdgeS005G012082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge10 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge9.trans hBridge8
  have hInt11 : (35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28650474924473542431601988244054529946121861644807405498507246486805007420763970721 : Int) * (411417685218008340169 : Int) * (487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401 : Int) = (11787312073823497154296993466435271392923210002076487096840849015734588013265449993200081927802924191849 : Int) * 35489676401334715314309390502276007496696751062223280756902061059385240554982859642281121 * 13725415798285887444681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P08LogP4 * (q11EdgeS005G012082P08LogY ^ 2)) = N3.frac (11787312073823497154296993466435271392923210002076487096840849015734588013265449993200081927802924191849) (487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11787312073823497154296993466435271392923210002076487096840849015734588013265449993200081927802924191849 : Int) * 487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401 = (11787312073823497154296993466435271392923210002076487096840849015734588013265449993200081927802924191849 : Int) * 487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P08LogP4 * (q11EdgeS005G012082P08LogY ^ 2)) = q11EdgeS005G012082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 4 q11EdgeS005G012082P08LogP4 q11EdgeS005G012082P08LogP5 q11EdgeS005G012082P08LogP4_exact hBridge19
theorem q11EdgeS005G012082P08LogP6_exact : (q11EdgeS005G012082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P08LogP6 := by
  have hBridge1 : q11EdgeS005G012082P08LogP6 = N3.frac (4849508648354744638093230662500106990507783571471391139742746910852671832323455623700687555159438405036140645574536209082481) (6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081) := by simp only [q11EdgeS005G012082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P08LogP5 = N3.frac (11787312073823497154296993466435271392923210002076487096840849015734588013265449993200081927802924191849) (487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401) := by simp only [q11EdgeS005G012082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge10 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge9.trans hBridge8
  have hInt11 : (487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11787312073823497154296993466435271392923210002076487096840849015734588013265449993200081927802924191849 : Int) * (411417685218008340169 : Int) * (6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081 : Int) = (4849508648354744638093230662500106990507783571471391139742746910852671832323455623700687555159438405036140645574536209082481 : Int) * 487110565154933342759787813438674777656466278742518132413706732569505966671441911568412466955435389428538167401 * 13725415798285887444681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P08LogP5 * (q11EdgeS005G012082P08LogY ^ 2)) = N3.frac (4849508648354744638093230662500106990507783571471391139742746910852671832323455623700687555159438405036140645574536209082481) (6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4849508648354744638093230662500106990507783571471391139742746910852671832323455623700687555159438405036140645574536209082481 : Int) * 6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081 = (4849508648354744638093230662500106990507783571471391139742746910852671832323455623700687555159438405036140645574536209082481 : Int) * 6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P08LogP5 * (q11EdgeS005G012082P08LogY ^ 2)) = q11EdgeS005G012082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08LogY ^ 2) 5 q11EdgeS005G012082P08LogP5 q11EdgeS005G012082P08LogP6 q11EdgeS005G012082P08LogP5_exact hBridge19
def q11EdgeS005G012082P08LogPositive : QI := ⟨((377526930661 : Rat) / 1099511627776), ((11797716601 : Rat) / 34359738368)⟩
theorem q11EdgeS005G012082P08LogPositive_exact : logPos q11EdgeS005G012082P08LogArgument q11EdgeS005G012082P08LogK = q11EdgeS005G012082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P08LogArgument q11EdgeS005G012082P08LogK q11EdgeS005G012082P08LogDown q11EdgeS005G012082P08LogUp q11EdgeS005G012082P08LogY q11EdgeS005G012082P08LogH0 q11EdgeS005G012082P08LogP6 q11EdgeS005G012082P08LogPositive
    q11EdgeS005G012082P08LogDown_exact q11EdgeS005G012082P08LogUp_exact q11EdgeS005G012082P08LogY_exact q11EdgeS005G012082P08LogH0_exact q11EdgeS005G012082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P08LogDown = N3.frac (48436042973) (68719476736) := by simp only [q11EdgeS005G012082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P08LogUp = N3.frac (774976687569) (1099511627776) := by simp only [q11EdgeS005G012082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P08LogY = N3.frac (-20283433763) (117155519709) := by simp only [q11EdgeS005G012082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P08LogH0 = N3.frac (63148603982951685922090813786979065244420903716518205545151371942542517117413319362286882751431297251597735040164) (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795) := by simp only [q11EdgeS005G012082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P08LogP6 = N3.frac (4849508648354744638093230662500106990507783571471391139742746910852671832323455623700687555159438405036140645574536209082481) (6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081) := by simp only [q11EdgeS005G012082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (48436042973 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (117155519709 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-20283433763 : Int) * 1 < (0 : Int) * 117155519709 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082P08LogY) = N3.frac (20283433763) (117155519709) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20283433763) (117155519709))
  have hInt18 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-20283433763 : Int) * (63148603982951685922090813786979065244420903716518205545151371942542517117413319362286882751431297251597735040164 : Int) * (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 : Int) = (-1280870526114118502629908599918957061752866805826597551158697158605137787762346757178911386492403911247946604607990638657132 : Int) * 117155519709 * 62512522528216445654172769391296596465913172438623160326425697346419932389501711984612933259280874976662398149795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0) = N3.frac (-1280870526114118502629908599918957061752866805826597551158697158605137787762346757178911386492403911247946604607990638657132) (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1280870526114118502629908599918957061752866805826597551158697158605137787762346757178911386492403911247946604607990638657132 : Int) * (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 : Int) = (-2561741052228237005259817199837914123505733611653195102317394317210275575524693514357822772984807822495893209215981277314264 : Int) * 1 * 7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) = N3.frac (-2561741052228237005259817199837914123505733611653195102317394317210275575524693514357822772984807822495893209215981277314264) (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (783277793339333925001155268912488006390476585695974725907070734796457681516954994823427517290926560603460371016060735897405451391438735509292429 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20283433763 : Int) * (4849508648354744638093230662500106990507783571471391139742746910852671832323455623700687555159438405036140645574536209082481 : Int) * (783277793339333925001155268912488006390476585695974725907070734796457681516954994823427517290926560603460371016060735897405451391438735509292429 : Int) = (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003 : Int) * 117155519709 * 6685795046489489215101402225921544747815946762990042927018489837771521344521092186514688710926305269124452730279174898533550505044081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) = N3.frac (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003) (783277793339333925001155268912488006390476585695974725907070734796457681516954994823427517290926560603460371016060735897405451391438735509292429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (117155519709 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-20283433763 : Int) * (-20283433763 : Int) * (13725415798285887444681 : Int) = (411417685218008340169 : Int) * 117155519709 * 117155519709 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) = N3.frac (411417685218008340169) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082P08LogY ^ 2) = (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogY) := pow_two q11EdgeS005G012082P08LogY
  have hBridge39 : (q11EdgeS005G012082P08LogY ^ 2) = N3.frac (411417685218008340169) (13725415798285887444681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 13725415798285887444681 - (411417685218008340169 : Int) * 1) * (13725415798285887444681 : Int) = (13313998113067879104512 : Int) * 1 * 13725415798285887444681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2)) = N3.frac (13313998113067879104512) (13725415798285887444681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (783277793339333925001155268912488006390476585695974725907070734796457681516954994823427517290926560603460371016060735897405451391438735509292429 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (13725415798285887444681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (759799135836033854770020601801697491617395613163336192205960347114609937087890002750647910739592893381708057963163771055488799233437894031966208 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13313998113067879104512 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003 : Int) * 13725415798285887444681 * (759799135836033854770020601801697491617395613163336192205960347114609937087890002750647910739592893381708057963163771055488799233437894031966208 : Int) = (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003 : Int) * 783277793339333925001155268912488006390476585695974725907070734796457681516954994823427517290926560603460371016060735897405451391438735509292429 * (13313998113067879104512 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))) = N3.frac (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003) (759799135836033854770020601801697491617395613163336192205960347114609937087890002750647910739592893381708057963163771055488799233437894031966208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (759799135836033854770020601801697491617395613163336192205960347114609937087890002750647910739592893381708057963163771055488799233437894031966208 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003 : Int) * (379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104 : Int) = (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003 : Int) * 1 * 759799135836033854770020601801697491617395613163336192205960347114609937087890002750647910739592893381708057963163771055488799233437894031966208 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2)))) = N3.frac (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003) (379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G012082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G012082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((774976687569 : Int) * 68719476736 - (48436042973 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082P08LogUp - q11EdgeS005G012082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (774976687568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (48436042973 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (774976687568 : Int) = (1 : Int) * 1099511627776 * (48436042973 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P08LogUp - q11EdgeS005G012082P08LogDown) / q11EdgeS005G012082P08LogDown) = N3.frac (1) (774976687568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2561741052228237005259817199837914123505733611653195102317394317210275575524693514357822772984807822495893209215981277314264 : Int) * 379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104 - (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003 : Int) * 7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655) * (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) = (-51160523341173310601963949825800932900627887145836752111530524850283469341490702877267960635731091277039683787422920119347223164433227882460849907 : Int) * 7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 * 379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) = N3.frac (-51160523341173310601963949825800932900627887145836752111530524850283469341490702877267960635731091277039683787422920119347223164433227882460849907) (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-51160523341173310601963949825800932900627887145836752111530524850283469341490702877267960635731091277039683787422920119347223164433227882460849907 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040) * (13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 : Int) = (4789362688272277862652683732919310563500137184721683963324387788657025163695791470654059630616395148591684668009772951614076475370539723723875610303741081741693 : Int) * 146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) + ((q11EdgeS005G012082P08LogK : Rat) * L2.lo)) = N3.frac (4789362688272277862652683732919310563500137184721683963324387788657025163695791470654059630616395148591684668009772951614076475370539723723875610303741081741693) (13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2561741052228237005259817199837914123505733611653195102317394317210275575524693514357822772984807822495893209215981277314264 : Int) * 379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104 + (98364687451999121793543450761501528122377897807879538632437083825953034962508654534602748962634877792828924405663164276369622367206003 : Int) * 7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655) * (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) = (-51160523265432501263924626044772475814271710491605770799463280103306914795506865956136296644086974575810827886944648326986586671628618659712227597 : Int) * 7323687065113768307455365282513160340326910420315831252446432658992569389648715283102562007193982155495136501477513256809655 * 379899567918016927385010300900848745808697806581668096102980173557304968543945001375323955369796446690854028981581885527744399616718947015983104 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) = N3.frac (-51160523265432501263924626044772475814271710491605770799463280103306914795506865956136296644086974575810827886944648326986586671628618659712227597) (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (774976687568 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-51160523265432501263924626044772475814271710491605770799463280103306914795506865956136296644086974575810827886944648326986586671628618659712227597 : Int) * 774976687568 + (1 : Int) * 146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040) * (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) = (-51160523265243771285339814900373423413062943545497920938239411447985041905933429521122985165670929264402566266429493139221176020924195154579970317 : Int) * 146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 * 774976687568 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) + ((q11EdgeS005G012082P08LogUp - q11EdgeS005G012082P08LogDown) / q11EdgeS005G012082P08LogDown)) = N3.frac (-51160523265243771285339814900373423413062943545497920938239411447985041905933429521122985165670929264402566266429493139221176020924195154579970317) (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-51160523265243771285339814900373423413062943545497920938239411447985041905933429521122985165670929264402566266429493139221176020924195154579970317 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040) * (13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 : Int) = (4789362695513483012948932765805429071324860673165598180360393005048814566901369389943127650764632456919036928962798637124905060486634480213539800963496482838147 : Int) * 146261333648436517043228965846826767136348655533942216999647366819562412889418825529499722817371631975978801157909025928181593852436794601153495040 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) + ((q11EdgeS005G012082P08LogUp - q11EdgeS005G012082P08LogDown) / q11EdgeS005G012082P08LogDown)) + ((q11EdgeS005G012082P08LogK : Rat) * L2.hi)) = N3.frac (4789362695513483012948932765805429071324860673165598180360393005048814566901369389943127650764632456919036928962798637124905060486634480213539800963496482838147) (13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (377526930661 : Int) * 13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 ≤ (4789362688272277862652683732919310563500137184721683963324387788657025163695791470654059630616395148591684668009772951614076475370539723723875610303741081741693 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4789362688272277862652683732919310563500137184721683963324387788657025163695791470654059630616395148591684668009772951614076475370539723723875610303741081741693 : Int) * 1099511627776 < ((377526930661 : Int)+1) * 13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) + ((q11EdgeS005G012082P08LogK : Rat) * L2.lo))) = N3.frac (377526930661) 1099511627776 := root129_rdn_cert (377526930661 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((377526931232 : Int)-1) * 13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 < (4789362695513483012948932765805429071324860673165598180360393005048814566901369389943127650764632456919036928962798637124905060486634480213539800963496482838147 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4789362695513483012948932765805429071324860673165598180360393005048814566901369389943127650764632456919036928962798637124905060486634480213539800963496482838147 : Int) * 1099511627776 ≤ (377526931232 : Int) * 13948567738383914665530106148417164529452195695299359989132630044895402230207331231069538385140574643705253711501028626268538842433623752704000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) + ((q11EdgeS005G012082P08LogUp - q11EdgeS005G012082P08LogDown) / q11EdgeS005G012082P08LogDown)) + ((q11EdgeS005G012082P08LogK : Rat) * L2.hi))) = N3.frac (377526931232) 1099511627776 := root129_rup_cert (377526931232 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082P08LogPositive.lo = N3.frac (377526930661) (1099511627776) := by simp only [q11EdgeS005G012082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082P08LogPositive.hi = N3.frac (11797716601) (34359738368) := by simp only [q11EdgeS005G012082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (377526930661 : Int) * 1099511627776 = (377526930661 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) + ((q11EdgeS005G012082P08LogK : Rat) * L2.lo))) = q11EdgeS005G012082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (377526931232 : Int) * 34359738368 = (11797716601 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082P08LogY * q11EdgeS005G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P08LogY) * q11EdgeS005G012082P08LogP6) / ((1 : Rat) - (q11EdgeS005G012082P08LogY ^ 2))))) + ((q11EdgeS005G012082P08LogUp - q11EdgeS005G012082P08LogDown) / q11EdgeS005G012082P08LogDown)) + ((q11EdgeS005G012082P08LogK : Rat) * L2.hi))) = q11EdgeS005G012082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082P08LogValue : QI := ⟨((377526930661 : Rat) / 1099511627776), ((11797716601 : Rat) / 34359738368)⟩
theorem q11EdgeS005G012082P08LogValue_exact : logI q11EdgeS005G012082P08LogArgument = q11EdgeS005G012082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P08LogArgument q11EdgeS005G012082P08LogK q11EdgeS005G012082P08LogPositive q11EdgeS005G012082P08LogValue q11EdgeS005G012082P08LogK_exact q11EdgeS005G012082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P08LogArgument = N3.frac (903003380042962421814836390012890207462721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (903003380042962421814836390012890207462721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P08LogPositive.lo = N3.frac (377526930661) (1099511627776) := by simp only [q11EdgeS005G012082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P08LogPositive.hi = N3.frac (11797716601) (34359738368) := by simp only [q11EdgeS005G012082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P08LogValue.lo = N3.frac (377526930661) (1099511627776) := by simp only [q11EdgeS005G012082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P08LogValue.hi = N3.frac (11797716601) (34359738368) := by simp only [q11EdgeS005G012082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (377526930661 : Int) * 1099511627776 = (377526930661 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P08LogPositive.lo = q11EdgeS005G012082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11797716601 : Int) * 34359738368 = (11797716601 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P08LogPositive.hi = q11EdgeS005G012082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P08AtanMagnitude : Rat := ((321726336195284246689 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P08AtanReduced : Rat := ((321726336195284246689 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P08AtanRatio : Rat := ((392760197368636986756 : Rat) / 3898306925845284246689)
def q11EdgeS005G012082P08AtanDown : Rat := ((27694356303 : Rat) / 274877906944)
def q11EdgeS005G012082P08AtanUp : Rat := ((110777425213 : Rat) / 1099511627776)
def q11EdgeS005G012082P08AtanIndex : Nat := 1
theorem q11EdgeS005G012082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P08AtanArgument = q11EdgeS005G012082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P08AtanArgument = N3.frac (-321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-321726336195284246689 : Int) * 1 < (0 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G012082P08AtanArgument) = N3.frac (321726336195284246689) (894145147412500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-321726336195284246689) (894145147412500000000))
  have hBridge8 : q11EdgeS005G012082P08AtanMagnitude = N3.frac (321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (321726336195284246689 : Int) * 894145147412500000000 = (321726336195284246689 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G012082P08AtanArgument) = q11EdgeS005G012082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G012082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P08AtanMagnitude = q11EdgeS005G012082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P08AtanMagnitude = N3.frac (321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (321726336195284246689 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P08AtanReduced = N3.frac (321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (321726336195284246689 : Int) * 894145147412500000000 = (321726336195284246689 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P08AtanMagnitude = q11EdgeS005G012082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P08AtanIndex_exact : atIdx q11EdgeS005G012082P08AtanReduced = q11EdgeS005G012082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P08AtanReduced = N3.frac (321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 894145147412500000000 ≤ (321726336195284246689 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (321726336195284246689 : Int) * 8 < (3 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G012082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G012082P08AtanIndex]
theorem q11EdgeS005G012082P08AtanRatio_exact : (q11EdgeS005G012082P08AtanReduced - (q11EdgeS005G012082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P08AtanReduced * ((q11EdgeS005G012082P08AtanIndex : Rat) / 4)) = q11EdgeS005G012082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P08AtanReduced = N3.frac (321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G012082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G012082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((321726336195284246689 : Int) * 4 - (1 : Int) * 894145147412500000000) * (894145147412500000000 : Int) = (98190049342159246689 : Int) * 894145147412500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P08AtanReduced - ((q11EdgeS005G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (98190049342159246689) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (321726336195284246689 : Int) * (1 : Int) * (3576580589650000000000 : Int) = (321726336195284246689 : Int) * 894145147412500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P08AtanReduced * ((q11EdgeS005G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (321726336195284246689) (3576580589650000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3576580589650000000000 + (321726336195284246689 : Int) * 1) * (3576580589650000000000 : Int) = (3898306925845284246689 : Int) * 1 * 3576580589650000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P08AtanReduced * ((q11EdgeS005G012082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3898306925845284246689) (3576580589650000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3898306925845284246689 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3898306925845284246689 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (98190049342159246689 : Int) * 3576580589650000000000 * (3898306925845284246689 : Int) = (392760197368636986756 : Int) * 894145147412500000000 * (3898306925845284246689 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P08AtanReduced - ((q11EdgeS005G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P08AtanReduced * ((q11EdgeS005G012082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (392760197368636986756) (3898306925845284246689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P08AtanRatio = N3.frac (392760197368636986756) (3898306925845284246689) := by simp only [q11EdgeS005G012082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3898306925845284246689 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3898306925845284246689 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (392760197368636986756 : Int) * 3898306925845284246689 = (392760197368636986756 : Int) * 3898306925845284246689 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P08AtanReduced - ((q11EdgeS005G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P08AtanReduced * ((q11EdgeS005G012082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P08AtanDown_exact : rdn q11EdgeS005G012082P08AtanRatio = q11EdgeS005G012082P08AtanDown := by
  have hBridge1 : q11EdgeS005G012082P08AtanRatio = N3.frac (392760197368636986756) (3898306925845284246689) := by simp only [q11EdgeS005G012082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3898306925845284246689 : Nat) := by decide +kernel
  have hInt3 : (110777425212 : Int) * 3898306925845284246689 ≤ (392760197368636986756 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (392760197368636986756 : Int) * 1099511627776 < ((110777425212 : Int)+1) * 3898306925845284246689 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P08AtanRatio) = N3.frac (110777425212) 1099511627776 := root129_rdn_cert (110777425212 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (110777425212 : Int) * 274877906944 = (27694356303 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P08AtanRatio) = q11EdgeS005G012082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P08AtanUp_exact : rup q11EdgeS005G012082P08AtanRatio = q11EdgeS005G012082P08AtanUp := by
  have hBridge1 : q11EdgeS005G012082P08AtanRatio = N3.frac (392760197368636986756) (3898306925845284246689) := by simp only [q11EdgeS005G012082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3898306925845284246689 : Nat) := by decide +kernel
  have hInt3 : ((110777425213 : Int)-1) * 3898306925845284246689 < (392760197368636986756 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (392760197368636986756 : Int) * 1099511627776 ≤ (110777425213 : Int) * 3898306925845284246689 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P08AtanRatio) = N3.frac (110777425213) 1099511627776 := root129_rup_cert (110777425213 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P08AtanUp = N3.frac (110777425213) (1099511627776) := by simp only [q11EdgeS005G012082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (110777425213 : Int) * 1099511627776 = (110777425213 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P08AtanRatio) = q11EdgeS005G012082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P08AtanH0 : Rat := ((944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G012082P08AtanH1 : Rat := ((12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G012082P08AtanH2 : Rat := ((32975713186451794534624120851209743703768005763376561921404523525192317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G012082P08AtanH3 : Rat := ((62307211790243589666932525527637196667272858951 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G012082P08AtanH4 : Rat := ((824233704645719915160215 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G012082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P08AtanP1 : Rat := ((766977371037515827809 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G012082P08AtanP2 : Rat := ((588254287683619222969078457614194537740481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G012082P08AtanP3 : Rat := ((451177727069128797962531217952500183986019824887551237124836129 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G012082P08AtanP4 : Rat := ((346043106978162246641673784274642065197106832489594757491546118025877139452906111361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G012082P08AtanP5 : Rat := ((265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G012082P08AtanP6 : Rat := ((203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G012082P08AtanH6_exact : hsum (-q11EdgeS005G012082P08AtanDown ^ 2) 6 0 = q11EdgeS005G012082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge8 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (-766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P08AtanH5_exact : hsum (-q11EdgeS005G012082P08AtanDown ^ 2) 5 1 = q11EdgeS005G012082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge8 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (-766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-766977371037515827809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH6)) = q11EdgeS005G012082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P08AtanDown ^ 2) 5 0 q11EdgeS005G012082P08AtanH6 q11EdgeS005G012082P08AtanH5 q11EdgeS005G012082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e74393877cfd724a : q11EdgeS005G012082P08AtanH4 = N3.frac (824233704645719915160215) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanH4_exact : hsum (-q11EdgeS005G012082P08AtanDown ^ 2) 4 2 = q11EdgeS005G012082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge8 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (-766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P08AtanH4 = N3.frac (824233704645719915160215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e74393877cfd724a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-766977371037515827809 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-766977371037515827809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH5) = N3.frac (-766977371037515827809) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-766977371037515827809 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824233704645719915160215 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH5)) = N3.frac (824233704645719915160215) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824233704645719915160215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824233704645719915160215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH5)) = q11EdgeS005G012082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P08AtanDown ^ 2) 4 1 q11EdgeS005G012082P08AtanH5 q11EdgeS005G012082P08AtanH4 q11EdgeS005G012082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f82dd27203c545b2 : q11EdgeS005G012082P08AtanH3 = N3.frac (62307211790243589666932525527637196667272858951) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanH3_exact : hsum (-q11EdgeS005G012082P08AtanDown ^ 2) 3 3 = q11EdgeS005G012082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge8 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (-766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P08AtanH3 = N3.frac (62307211790243589666932525527637196667272858951) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f82dd27203c545b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P08AtanH4 = N3.frac (824233704645719915160215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e74393877cfd724a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-766977371037515827809 : Int) * (824233704645719915160215 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-70240955545520728518865304020084190509713215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH4) = N3.frac (-70240955545520728518865304020084190509713215) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-70240955545520728518865304020084190509713215 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62307211790243589666932525527637196667272858951 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH4)) = N3.frac (62307211790243589666932525527637196667272858951) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62307211790243589666932525527637196667272858951 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62307211790243589666932525527637196667272858951 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH4)) = q11EdgeS005G012082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P08AtanDown ^ 2) 3 2 q11EdgeS005G012082P08AtanH4 q11EdgeS005G012082P08AtanH3 q11EdgeS005G012082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04d33c0263acb694 : q11EdgeS005G012082P08AtanH2 = N3.frac (32975713186451794534624120851209743703768005763376561921404523525192317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanH2_exact : hsum (-q11EdgeS005G012082P08AtanDown ^ 2) 2 4 = q11EdgeS005G012082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge8 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (-766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P08AtanH2 = N3.frac (32975713186451794534624120851209743703768005763376561921404523525192317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_04d33c0263acb694
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P08AtanH3 = N3.frac (62307211790243589666932525527637196667272858951) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f82dd27203c545b2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-766977371037515827809 : Int) * (62307211790243589666932525527637196667272858951 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-47788221495558738481128347199688257230591233038684675063024860368359 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH3) = N3.frac (-47788221495558738481128347199688257230591233038684675063024860368359) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-47788221495558738481128347199688257230591233038684675063024860368359 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32975713186451794534624120851209743703768005763376561921404523525192317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH3)) = N3.frac (32975713186451794534624120851209743703768005763376561921404523525192317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32975713186451794534624120851209743703768005763376561921404523525192317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32975713186451794534624120851209743703768005763376561921404523525192317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH3)) = q11EdgeS005G012082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P08AtanDown ^ 2) 2 3 q11EdgeS005G012082P08AtanH3 q11EdgeS005G012082P08AtanH2 q11EdgeS005G012082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_853b9fb42b44519f : q11EdgeS005G012082P08AtanH1 = N3.frac (12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanH1_exact : hsum (-q11EdgeS005G012082P08AtanDown ^ 2) 1 5 = q11EdgeS005G012082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge8 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (-766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P08AtanH1 = N3.frac (12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_853b9fb42b44519f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P08AtanH2 = N3.frac (32975713186451794534624120851209743703768005763376561921404523525192317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_04d33c0263acb694
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-766977371037515827809 : Int) * (32975713186451794534624120851209743703768005763376561921404523525192317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-25291625807831941368180072919087137201891779108440985954199704776329493858063411638181743453 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH2) = N3.frac (-25291625807831941368180072919087137201891779108440985954199704776329493858063411638181743453) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-25291625807831941368180072919087137201891779108440985954199704776329493858063411638181743453 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH2)) = N3.frac (12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH2)) = q11EdgeS005G012082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P08AtanDown ^ 2) 1 4 q11EdgeS005G012082P08AtanH2 q11EdgeS005G012082P08AtanH1 q11EdgeS005G012082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f68b0a31d60acef : q11EdgeS005G012082P08AtanH0 = N3.frac (944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanH0_exact : hsum (-q11EdgeS005G012082P08AtanDown ^ 2) 0 6 = q11EdgeS005G012082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge8 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (-766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P08AtanH0 = N3.frac (944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6f68b0a31d60acef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P08AtanH1 = N3.frac (12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_853b9fb42b44519f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-766977371037515827809 : Int) * (12472266736796938467309085221844508060471369967656844346056026053694000324967963875175182605801 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3188648784222390745930361298534396193257555162776919327258404384352227429804758832257573965208194949840120746840003 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH1) = N3.frac (-3188648784222390745930361298534396193257555162776919327258404384352227429804758832257573965208194949840120746840003) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3188648784222390745930361298534396193257555162776919327258404384352227429804758832257573965208194949840120746840003 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH1)) = N3.frac (944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P08AtanDown ^ 2)) * q11EdgeS005G012082P08AtanH1)) = q11EdgeS005G012082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P08AtanDown ^ 2) 0 5 q11EdgeS005G012082P08AtanH1 q11EdgeS005G012082P08AtanH0 q11EdgeS005G012082P08AtanH1_exact hBridge33
theorem q11EdgeS005G012082P08AtanP0_exact : (q11EdgeS005G012082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8809e93a8341a70 : q11EdgeS005G012082P08AtanP1 = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanP1_exact : (q11EdgeS005G012082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P08AtanP1 = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8809e93a8341a70
  have hBridge2 : q11EdgeS005G012082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge10 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (766977371037515827809 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P08AtanP0 * (q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (766977371037515827809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (766977371037515827809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P08AtanP0 * (q11EdgeS005G012082P08AtanDown ^ 2)) = q11EdgeS005G012082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08AtanDown ^ 2) 0 q11EdgeS005G012082P08AtanP0 q11EdgeS005G012082P08AtanP1 q11EdgeS005G012082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b30840bd65aee14c : q11EdgeS005G012082P08AtanP2 = N3.frac (588254287683619222969078457614194537740481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanP2_exact : (q11EdgeS005G012082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P08AtanP2 = N3.frac (588254287683619222969078457614194537740481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b30840bd65aee14c
  have hBridge2 : q11EdgeS005G012082P08AtanP1 = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8809e93a8341a70
  have hBridge3 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge10 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (766977371037515827809 : Int) * (766977371037515827809 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (588254287683619222969078457614194537740481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P08AtanP1 * (q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (588254287683619222969078457614194537740481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588254287683619222969078457614194537740481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (588254287683619222969078457614194537740481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P08AtanP1 * (q11EdgeS005G012082P08AtanDown ^ 2)) = q11EdgeS005G012082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08AtanDown ^ 2) 1 q11EdgeS005G012082P08AtanP1 q11EdgeS005G012082P08AtanP2 q11EdgeS005G012082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6a3471c874e874d1 : q11EdgeS005G012082P08AtanP3 = N3.frac (451177727069128797962531217952500183986019824887551237124836129) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanP3_exact : (q11EdgeS005G012082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P08AtanP3 = N3.frac (451177727069128797962531217952500183986019824887551237124836129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a3471c874e874d1
  have hBridge2 : q11EdgeS005G012082P08AtanP2 = N3.frac (588254287683619222969078457614194537740481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b30840bd65aee14c
  have hBridge3 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge10 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (588254287683619222969078457614194537740481 : Int) * (766977371037515827809 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (451177727069128797962531217952500183986019824887551237124836129 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P08AtanP2 * (q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (451177727069128797962531217952500183986019824887551237124836129) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (451177727069128797962531217952500183986019824887551237124836129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (451177727069128797962531217952500183986019824887551237124836129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P08AtanP2 * (q11EdgeS005G012082P08AtanDown ^ 2)) = q11EdgeS005G012082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08AtanDown ^ 2) 2 q11EdgeS005G012082P08AtanP2 q11EdgeS005G012082P08AtanP3 q11EdgeS005G012082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54df07122a342723 : q11EdgeS005G012082P08AtanP4 = N3.frac (346043106978162246641673784274642065197106832489594757491546118025877139452906111361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanP4_exact : (q11EdgeS005G012082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P08AtanP4 = N3.frac (346043106978162246641673784274642065197106832489594757491546118025877139452906111361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_54df07122a342723
  have hBridge2 : q11EdgeS005G012082P08AtanP3 = N3.frac (451177727069128797962531217952500183986019824887551237124836129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a3471c874e874d1
  have hBridge3 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge10 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (451177727069128797962531217952500183986019824887551237124836129 : Int) * (766977371037515827809 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (346043106978162246641673784274642065197106832489594757491546118025877139452906111361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P08AtanP3 * (q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (346043106978162246641673784274642065197106832489594757491546118025877139452906111361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346043106978162246641673784274642065197106832489594757491546118025877139452906111361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (346043106978162246641673784274642065197106832489594757491546118025877139452906111361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P08AtanP3 * (q11EdgeS005G012082P08AtanDown ^ 2)) = q11EdgeS005G012082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08AtanDown ^ 2) 3 q11EdgeS005G012082P08AtanP3 q11EdgeS005G012082P08AtanP4 q11EdgeS005G012082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_edad77597f21bc8b : q11EdgeS005G012082P08AtanP5 = N3.frac (265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanP5_exact : (q11EdgeS005G012082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P08AtanP5 = N3.frac (265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_edad77597f21bc8b
  have hBridge2 : q11EdgeS005G012082P08AtanP4 = N3.frac (346043106978162246641673784274642065197106832489594757491546118025877139452906111361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_54df07122a342723
  have hBridge3 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge10 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346043106978162246641673784274642065197106832489594757491546118025877139452906111361 : Int) * (766977371037515827809 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P08AtanP4 * (q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P08AtanP4 * (q11EdgeS005G012082P08AtanDown ^ 2)) = q11EdgeS005G012082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08AtanDown ^ 2) 4 q11EdgeS005G012082P08AtanP4 q11EdgeS005G012082P08AtanP5 q11EdgeS005G012082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6c6ee4d1340df538 : q11EdgeS005G012082P08AtanP6 = N3.frac (203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanP6_exact : (q11EdgeS005G012082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P08AtanP6 = N3.frac (203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6c6ee4d1340df538
  have hBridge2 : q11EdgeS005G012082P08AtanP5 = N3.frac (265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_edad77597f21bc8b
  have hBridge3 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27694356303 : Int) * (27694356303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (766977371037515827809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P08AtanDown ^ 2) = (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanDown) := pow_two q11EdgeS005G012082P08AtanDown
  have hBridge10 : (q11EdgeS005G012082P08AtanDown ^ 2) = N3.frac (766977371037515827809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (265407232455764727956568639270859735345284478872049583528905640034984915323631505371397718069463054638049 : Int) * (766977371037515827809 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P08AtanP5 * (q11EdgeS005G012082P08AtanDown ^ 2)) = N3.frac (203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P08AtanP5 * (q11EdgeS005G012082P08AtanDown ^ 2)) = q11EdgeS005G012082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P08AtanDown ^ 2) 5 q11EdgeS005G012082P08AtanP5 q11EdgeS005G012082P08AtanP6 q11EdgeS005G012082P08AtanP5_exact hBridge19
def q11EdgeS005G012082P08AtanSeries : QI := ⟨((25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073 : Rat) / (5005 * 2 ^ 494)), ((25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G012082P08AtanShifted : QI := ⟨((8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Rat) / (477313995361328125 * 2 ^ 494)), ((8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G012082P08AtanPositive : QI := ⟨((8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Rat) / (477313995361328125 * 2 ^ 494)), ((8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G012082P08AtanValue : QI := ⟨((-379761751609 : Rat) / 1099511627776), ((-189880875803 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_66decd2b4df6d388 : q11EdgeS005G012082P08AtanSeries.lo = N3.frac (25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_895ca1989c32d2a3 : q11EdgeS005G012082P08AtanSeries.hi = N3.frac (25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanSeries_exact : atser q11EdgeS005G012082P08AtanRatio = q11EdgeS005G012082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P08AtanRatio q11EdgeS005G012082P08AtanDown q11EdgeS005G012082P08AtanUp q11EdgeS005G012082P08AtanH0 q11EdgeS005G012082P08AtanP6 q11EdgeS005G012082P08AtanSeries
    q11EdgeS005G012082P08AtanDown_exact q11EdgeS005G012082P08AtanUp_exact q11EdgeS005G012082P08AtanH0_exact q11EdgeS005G012082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P08AtanDown = N3.frac (27694356303) (274877906944) := by simp only [q11EdgeS005G012082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P08AtanUp = N3.frac (110777425213) (1099511627776) := by simp only [q11EdgeS005G012082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P08AtanH0 = N3.frac (944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6f68b0a31d60acef
  have hBridge7 : q11EdgeS005G012082P08AtanP6 = N3.frac (203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6c6ee4d1340df538
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (27694356303 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27694356303 : Int) * (944922125316519765299534041111171310991473671032797891120247405655310452696846871504898207792960087657069365269917757 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (26169010017103715032147231254410228320269492040625714795671131469729544881066704504087508776364367922632991478571156129864572371 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanH0) = N3.frac (26169010017103715032147231254410228320269492040625714795671131469729544881066704504087508776364367922632991478571156129864572371) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27694356303 : Int) * (203561341403265276874732922872445714226257075994994638626129061019685664945337936981720805464396784412669682448067205103704641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5637500318338654585396799863994129830807279420680329766686744621542003302057665845514736384599153928491950773162638471831376393128702223 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanP6) = N3.frac (5637500318338654585396799863994129830807279420680329766686744621542003302057665845514736384599153928491950773162638471831376393128702223) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5637500318338654585396799863994129830807279420680329766686744621542003302057665845514736384599153928491950773162638471831376393128702223 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5637500318338654585396799863994129830807279420680329766686744621542003302057665845514736384599153928491950773162638471831376393128702223 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanP6) / (13 : Rat)) = N3.frac (5637500318338654585396799863994129830807279420680329766686744621542003302057665845514736384599153928491950773162638471831376393128702223) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((26169010017103715032147231254410228320269492040625714795671131469729544881066704504087508776364367922632991478571156129864572371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5637500318338654585396799863994129830807279420680329766686744621542003302057665845514736384599153928491950773162638471831376393128702223 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanH0) - ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanP6) / (13 : Rat))) = N3.frac (25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((26169010017103715032147231254410228320269492040625714795671131469729544881066704504087508776364367922632991478571156129864572371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5637500318338654585396799863994129830807279420680329766686744621542003302057665845514736384599153928491950773162638471831376393128702223 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25704568405289492095580501327739201180917135442512739652185377294337851451151883284173335202671014345338914941523979762284463230816932319247888648144783 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanH0) + ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanP6) / (13 : Rat))) = N3.frac (25704568405289492095580501327739201180917135442512739652185377294337851451151883284173335202671014345338914941523979762284463230816932319247888648144783) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((110777425213 : Int) * 274877906944 - (27694356303 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082P08AtanUp - q11EdgeS005G012082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((25704568405289492095580501327739201180917135442512739652185377294337851451151883284173335202671014345338914941523979762284463230816932319247888648144783 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanH0) + ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P08AtanUp - q11EdgeS005G012082P08AtanDown)) = N3.frac (25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082P08AtanSeries.lo = N3.frac (25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66decd2b4df6d388
  have hBridge52 : q11EdgeS005G012082P08AtanSeries.hi = N3.frac (25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_895ca1989c32d2a3
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanH0) - ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanP6) / (13 : Rat))) = q11EdgeS005G012082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanH0) + ((q11EdgeS005G012082P08AtanDown * q11EdgeS005G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P08AtanUp - q11EdgeS005G012082P08AtanDown)) = q11EdgeS005G012082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5fc51fb556fa2dbc : q11EdgeS005G012082P08AtanShifted.lo = N3.frac (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_983c9fac84ceba3a : q11EdgeS005G012082P08AtanShifted.hi = N3.frac (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanShifted_exact : atanS q11EdgeS005G012082P08AtanReduced = q11EdgeS005G012082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P08AtanReduced q11EdgeS005G012082P08AtanRatio q11EdgeS005G012082P08AtanIndex q11EdgeS005G012082P08AtanSeries q11EdgeS005G012082P08AtanShifted
    q11EdgeS005G012082P08AtanIndex_exact q11EdgeS005G012082P08AtanRatio_exact q11EdgeS005G012082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P08AtanSeries.lo = N3.frac (25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66decd2b4df6d388
  have hBridge9 : q11EdgeS005G012082P08AtanSeries.hi = N3.frac (25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_895ca1989c32d2a3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (25704568405285151220335380563708445645021859962543018047031453440417502657793295941630750799969967998322773592999040960189127999193622159425179547433073 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G012082P08AtanSeries.lo) = N3.frac (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (25704568405522313075746870126919960583059821054956898052840739015407218391753425660941818825470859862703547686844403213205382412932602122841566494754703 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G012082P08AtanSeries.hi) = N3.frac (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082P08AtanShifted.lo = N3.frac (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fc51fb556fa2dbc
  have hBridge21 : q11EdgeS005G012082P08AtanShifted.hi = N3.frac (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_983c9fac84ceba3a
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G012082P08AtanSeries.lo) = q11EdgeS005G012082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G012082P08AtanSeries.hi) = q11EdgeS005G012082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c95de4e26a1eb205 : q11EdgeS005G012082P08AtanPositive.lo = N3.frac (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30624cdd81cab999 : q11EdgeS005G012082P08AtanPositive.hi = N3.frac (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P08AtanPositive_exact : atanP q11EdgeS005G012082P08AtanMagnitude = q11EdgeS005G012082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P08AtanMagnitude q11EdgeS005G012082P08AtanReduced q11EdgeS005G012082P08AtanShifted q11EdgeS005G012082P08AtanPositive
    q11EdgeS005G012082P08AtanReduced_exact q11EdgeS005G012082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P08AtanMagnitude = N3.frac (321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (321726336195284246689 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P08AtanShifted.lo = N3.frac (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fc51fb556fa2dbc
  have hBridge10 : q11EdgeS005G012082P08AtanShifted.hi = N3.frac (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_983c9fac84ceba3a
  have hBridge11 : q11EdgeS005G012082P08AtanPositive.lo = N3.frac (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c95de4e26a1eb205
  have hBridge12 : q11EdgeS005G012082P08AtanPositive.hi = N3.frac (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30624cdd81cab999
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P08AtanShifted.lo = q11EdgeS005G012082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P08AtanShifted.hi = q11EdgeS005G012082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P08AtanValue_exact : atanI q11EdgeS005G012082P08AtanArgument = q11EdgeS005G012082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P08AtanArgument q11EdgeS005G012082P08AtanMagnitude q11EdgeS005G012082P08AtanPositive q11EdgeS005G012082P08AtanValue
    q11EdgeS005G012082P08AtanMagnitude_exact q11EdgeS005G012082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P08AtanArgument = N3.frac (-321726336195284246689) (894145147412500000000) := by simp only [q11EdgeS005G012082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-321726336195284246689 : Int) * 1 < (0 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P08AtanPositive.lo = N3.frac (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c95de4e26a1eb205
  have hBridge10 : q11EdgeS005G012082P08AtanPositive.hi = N3.frac (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30624cdd81cab999
  have hBridge11 : (-q11EdgeS005G012082P08AtanPositive.hi) = N3.frac (-8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-379761751609 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24306363130954583348405460679201977048195867664980266058173013670942788129036605803449773183430629276055558765070855617743843092790028795166107101828968956855259758592 rfl
  have hInt14 : (-8432054828555360781434898649336229063063106187806135536931906558928007998233422438413644634670246102332616758412180634241837293843568365654762157475311002259487423583 : Int) * 1099511627776 < ((-379761751609 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106686078938449648570936406914893827228716247579391145030237239877501797202342522647308138183085279655275282214519612868214904514405373518240290171031043144740241407 rfl
  have hBridge15 : (rdn (-q11EdgeS005G012082P08AtanPositive.hi)) = N3.frac (-379761751609) 1099511627776 := root129_rdn_cert (-379761751609 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G012082P08AtanPositive.lo) = N3.frac (-8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-379761751606 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 348487734849188329350574060471940434060571831436075505460071479005046352852898918432411393811362477293628976848191530774882657729726972048996271894489287475620478975 rfl
  have hInt19 : (-8432054828532743264352353529766663206377972106591867645457118871149188071381172266766348305925852706529118914028634691926198247729762007720509195949083061961669510049 : Int) * 1099511627776 ≤ (-379761751606 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24064561475043844667625823025644930441364012081123581697743179431815243573386049407664669927802352078417205070437183699837175339574707196635351120105510712524379521024 rfl
  have hBridge20 : (rup (-q11EdgeS005G012082P08AtanPositive.lo)) = N3.frac (-379761751606) 1099511627776 := root129_rup_cert (-379761751606 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G012082P08AtanValue.lo = N3.frac (-379761751609) (1099511627776) := by simp only [q11EdgeS005G012082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G012082P08AtanValue.hi = N3.frac (-189880875803) (549755813888) := by simp only [q11EdgeS005G012082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-379761751609 : Int) * 1099511627776 = (-379761751609 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G012082P08AtanPositive.hi)) = q11EdgeS005G012082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-379761751606 : Int) * 549755813888 = (-189880875803 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G012082P08AtanPositive.lo)) = q11EdgeS005G012082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G012082P08 : EV := ⟨⟨((-58161911841 : Rat) / 1099511627776), ((-29080955861 : Rat) / 549755813888)⟩, ⟨((377526930661 : Rat) / 2199023255552), ((11797716601 : Rat) / 68719476736)⟩, ⟨((-379761751609 : Rat) / 1099511627776), ((-189880875803 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G012082P08AtU_exact : edge q11EdgeS005G012082P08U q11EdgeS005G012082Y = q11EdgeS005G012082P08 := by
  refine q11Edge082_exact q11EdgeS005G012082P08U q11EdgeS005G012082Y q11EdgeS005G012082P08LogArgument q11EdgeS005G012082P08AtanArgument q11EdgeS005G012082P08LogValue q11EdgeS005G012082P08AtanValue q11EdgeS005G012082P08
    q11EdgeS005G012082P08LogArgument_exact q11EdgeS005G012082P08AtanArgument_exact q11EdgeS005G012082P08LogValue_exact q11EdgeS005G012082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P08U = N3.frac (-321726336195284246689) (800359831592118445000) := by simp only [q11EdgeS005G012082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-321726336195284246689 : Int) * 1 < (0 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G012082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P08LogValue.lo = N3.frac (377526930661) (1099511627776) := by simp only [q11EdgeS005G012082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P08LogValue.hi = N3.frac (11797716601) (34359738368) := by simp only [q11EdgeS005G012082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (377526930661 : Int) * (2199023255552 : Int) = (377526930661 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.lo) = N3.frac (377526930661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (11797716601 : Int) * (68719476736 : Int) = (11797716601 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.hi) = N3.frac (11797716601) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P08AtanValue.lo = N3.frac (-379761751609) (1099511627776) := by simp only [q11EdgeS005G012082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P08AtanValue.hi = N3.frac (-189880875803) (549755813888) := by simp only [q11EdgeS005G012082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((11797716601 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-56921760135 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.hi) - (1 : Rat)) = N3.frac (-56921760135) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (11000061765504692264426799104000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-321726336195284246689 : Int) * (-56921760135 : Int) * (11000061765504692264426799104000 : Int) = (3662645867604067681635085188603 : Int) * 800359831592118445000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.hi) - (1 : Rat))) = N3.frac (3662645867604067681635085188603) (11000061765504692264426799104000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (-379761751609 : Int) * (5500030882752346132213399552 : Int) = (-2122263296087865712885703125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P08AtanValue.lo) = N3.frac (-2122263296087865712885703125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000061765504692264426799104000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (11000061765504692264426799104000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3662645867604067681635085188603 : Int) * 5500030882752346132213399552 + (-2122263296087865712885703125 : Int) * 11000061765504692264426799104000) * (11000061765504692264426799104000 : Int) = (-581880724571663744136321061397 : Int) * 11000061765504692264426799104000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P08AtanValue.lo)) = N3.frac (-581880724571663744136321061397) (11000061765504692264426799104000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((377526930661 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1821496324891 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1821496324891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-321726336195284246689 : Int) * (-1821496324891 : Int) * (1760009882480750762308287856640000 : Int) = (586023339000356567029120935035899 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.lo) - (1 : Rat))) = N3.frac (586023339000356567029120935035899) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2750015441376173066106699776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (-189880875803 : Int) * (2750015441376173066106699776 : Int) = (-1061131648035550245685859375 : Int) * 160071966318423689 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P08AtanValue.hi) = N3.frac (-1061131648035550245685859375) (2750015441376173066106699776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2750015441376173066106699776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((586023339000356567029120935035899 : Int) * 2750015441376173066106699776 + (-1061131648035550245685859375 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (-93100915742395590209829064964101 : Int) * 1760009882480750762308287856640000 * 2750015441376173066106699776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P08AtanValue.hi)) = N3.frac (-93100915742395590209829064964101) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000061765504692264426799104000 : Nat) := by decide +kernel
  have hInt79 : (-58161911841 : Int) * 11000061765504692264426799104000 ≤ (-581880724571663744136321061397 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-581880724571663744136321061397 : Int) * 1099511627776 < ((-58161911841 : Int)+1) * 11000061765504692264426799104000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P08AtanValue.lo))) = N3.frac (-58161911841) 1099511627776 := root129_rdn_cert (-58161911841 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt83 : ((-58161911722 : Int)-1) * 1760009882480750762308287856640000 < (-93100915742395590209829064964101 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-93100915742395590209829064964101 : Int) * 1099511627776 ≤ (-58161911722 : Int) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P08AtanValue.hi))) = N3.frac (-58161911722) 1099511627776 := root129_rup_cert (-58161911722 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P08.g.lo = N3.frac (-58161911841) (1099511627776) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-58161911841 : Int) * 1099511627776 = (-58161911841 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P08AtanValue.lo))) = q11EdgeS005G012082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P08.g.hi = N3.frac (-29080955861) (549755813888) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-58161911722 : Int) * 549755813888 = (-29080955861 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P08AtanValue.hi))) = q11EdgeS005G012082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P08.l.lo = N3.frac (377526930661) (2199023255552) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (377526930661 : Int) * 2199023255552 = (377526930661 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.lo) = q11EdgeS005G012082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P08.l.hi = N3.frac (11797716601) (68719476736) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (11797716601 : Int) * 68719476736 = (11797716601 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P08LogValue.hi) = q11EdgeS005G012082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P08.a.lo = N3.frac (-379761751609) (1099511627776) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-379761751609 : Int) * 1099511627776 = (-379761751609 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P08AtanValue.lo = q11EdgeS005G012082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P08.a.hi = N3.frac (-189880875803) (549755813888) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-189880875803 : Int) * 549755813888 = (-189880875803 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P08AtanValue.hi = q11EdgeS005G012082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P08_exact : edge (q11EdgeS005G012082X - pinnedEdge 8) q11EdgeS005G012082Y = q11EdgeS005G012082P08 := by
  rw [q11EdgeS005G012082P08U_exact]
  exact q11EdgeS005G012082P08AtU_exact

end Li2Lean.P0.Q11Data
end
