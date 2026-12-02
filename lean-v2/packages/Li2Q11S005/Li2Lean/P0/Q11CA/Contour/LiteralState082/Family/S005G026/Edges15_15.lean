/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G026.Coordinates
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

def q11EdgeS005G026082E2U : Rat := ((-22201884166187453210911 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082E2LogArgument : Rat := ((562157280398993745208292342376732843849449921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082E2AtanArgument : Rat := ((-22201884166187453210911 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082E2U_exact : q11EdgeS005G026082X - 2 = q11EdgeS005G026082E2U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 1 - (2 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (-22201884166187453210911 : Int) * 11811754332707400805000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - (2 : Rat)) = N3.frac (-22201884166187453210911) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082E2U = N3.frac (-22201884166187453210911) (11811754332707400805000) := by simp only [q11EdgeS005G026082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-22201884166187453210911 : Int) * 11811754332707400805000 = (-22201884166187453210911 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - (2 : Rat)) = q11EdgeS005G026082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082E2LogArgument_exact : q11EdgeS005G026082E2U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082E2LogArgument := by
  have hBridge1 : q11EdgeS005G026082E2U = N3.frac (-22201884166187453210911) (11811754332707400805000) := by simp only [q11EdgeS005G026082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-22201884166187453210911 : Int) * (-22201884166187453210911 : Int) * (139517540416232055270338490418914648025000000 : Int) = (492923660528805144506416717376732843849449921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E2U * q11EdgeS005G026082E2U) = N3.frac (492923660528805144506416717376732843849449921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2U ^ 2) = (q11EdgeS005G026082E2U * q11EdgeS005G026082E2U) := pow_two q11EdgeS005G026082E2U
  have hBridge8 : (q11EdgeS005G026082E2U ^ 2) = N3.frac (492923660528805144506416717376732843849449921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * (1664134848745000000 : Int) * (5580701616649282210813539616756585921 : Int) = (2769344794807544028075025000000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G026082Y * q11EdgeS005G026082Y) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G026082Y ^ 2) = (q11EdgeS005G026082Y * q11EdgeS005G026082Y) := pow_two q11EdgeS005G026082Y
  have hBridge16 : (q11EdgeS005G026082Y ^ 2) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := hBridge15.trans hBridge14
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((492923660528805144506416717376732843849449921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (562157280398993745208292342376732843849449921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082E2U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (562157280398993745208292342376732843849449921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082E2LogArgument = N3.frac (562157280398993745208292342376732843849449921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (562157280398993745208292342376732843849449921 : Int) * 139517540416232055270338490418914648025000000 = (562157280398993745208292342376732843849449921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082E2U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082E2AtanArgument_exact : q11EdgeS005G026082E2U / q11EdgeS005G026082Y = q11EdgeS005G026082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G026082E2U = N3.frac (-22201884166187453210911) (11811754332707400805000) := by simp only [q11EdgeS005G026082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-22201884166187453210911 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (-22201884166187453210911 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E2U / q11EdgeS005G026082Y) = N3.frac (-22201884166187453210911) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082E2AtanArgument = N3.frac (-22201884166187453210911) (8320674243725000000000) := by simp only [q11EdgeS005G026082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-22201884166187453210911 : Int) * 8320674243725000000000 = (-22201884166187453210911 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082E2U / q11EdgeS005G026082Y) = q11EdgeS005G026082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082E2LogK : Int := 2
def q11EdgeS005G026082E2LogDown : Rat := ((1107564082253 : Rat) / 1099511627776)
def q11EdgeS005G026082E2LogUp : Rat := ((553782041127 : Rat) / 549755813888)
def q11EdgeS005G026082E2LogY : Rat := ((8052454477 : Rat) / 2207075710029)
theorem q11EdgeS005G026082E2LogK_exact : logRed q11EdgeS005G026082E2LogArgument = q11EdgeS005G026082E2LogK := by
  have hBridge1 : q11EdgeS005G026082E2LogArgument = N3.frac (562157280398993745208292342376732843849449921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-50155333724694163062028281430144323194171519 : Int) * 562157280398993745208292342376732843849449921 + (202090618283990748293116905430357385935871579 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082E2LogArgument.num = (562157280398993745208292342376732843849449921 : Int) ∧ q11EdgeS005G026082E2LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (-50155333724694163062028281430144323194171519) (202090618283990748293116905430357385935871579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 562157280398993745208292342376732843849449921 := by decide +kernel
  have hInt6 : (562157280398993745208292342376732843849449921 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 562157280398993745208292342376732843849449921 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (558070161664928221081353961675658592100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (562157280398993745208292342376732843849449921 : Int) * 1 * (558070161664928221081353961675658592100000000 : Int) = (562157280398993745208292342376732843849449921 : Int) * 139517540416232055270338490418914648025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082E2LogArgument / pow2z (2 : Int)) = N3.frac (562157280398993745208292342376732843849449921) (558070161664928221081353961675658592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (558070161664928221081353961675658592100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (562157280398993745208292342376732843849449921 : Int) * 3 ≤ (4 : Int) * 558070161664928221081353961675658592100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (558070161664928221081353961675658592100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 558070161664928221081353961675658592100000000 ≤ (562157280398993745208292342376732843849449921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 146 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 562157280398993745208292342376732843849449921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G026082E2LogDown_exact : rdn (q11EdgeS005G026082E2LogArgument / pow2z q11EdgeS005G026082E2LogK) = q11EdgeS005G026082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G026082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G026082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogArgument = N3.frac (562157280398993745208292342376732843849449921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (558070161664928221081353961675658592100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (562157280398993745208292342376732843849449921 : Int) * 1 * (558070161664928221081353961675658592100000000 : Int) = (562157280398993745208292342376732843849449921 : Int) * 139517540416232055270338490418914648025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E2LogArgument / pow2z q11EdgeS005G026082E2LogK) = N3.frac (562157280398993745208292342376732843849449921) (558070161664928221081353961675658592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (558070161664928221081353961675658592100000000 : Nat) := by decide +kernel
  have hInt17 : (1107564082253 : Int) * 558070161664928221081353961675658592100000000 ≤ (562157280398993745208292342376732843849449921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (562157280398993745208292342376732843849449921 : Int) * 1099511627776 < ((1107564082253 : Int)+1) * 558070161664928221081353961675658592100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082E2LogArgument / pow2z q11EdgeS005G026082E2LogK)) = N3.frac (1107564082253) 1099511627776 := root129_rdn_cert (1107564082253 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082E2LogDown = N3.frac (1107564082253) (1099511627776) := by simp only [q11EdgeS005G026082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1107564082253 : Int) * 1099511627776 = (1107564082253 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082E2LogArgument / pow2z q11EdgeS005G026082E2LogK)) = q11EdgeS005G026082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082E2LogUp_exact : rup (q11EdgeS005G026082E2LogArgument / pow2z q11EdgeS005G026082E2LogK) = q11EdgeS005G026082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G026082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G026082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogArgument = N3.frac (562157280398993745208292342376732843849449921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (558070161664928221081353961675658592100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (562157280398993745208292342376732843849449921 : Int) * 1 * (558070161664928221081353961675658592100000000 : Int) = (562157280398993745208292342376732843849449921 : Int) * 139517540416232055270338490418914648025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E2LogArgument / pow2z q11EdgeS005G026082E2LogK) = N3.frac (562157280398993745208292342376732843849449921) (558070161664928221081353961675658592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (558070161664928221081353961675658592100000000 : Nat) := by decide +kernel
  have hInt17 : ((1107564082254 : Int)-1) * 558070161664928221081353961675658592100000000 < (562157280398993745208292342376732843849449921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (562157280398993745208292342376732843849449921 : Int) * 1099511627776 ≤ (1107564082254 : Int) * 558070161664928221081353961675658592100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082E2LogArgument / pow2z q11EdgeS005G026082E2LogK)) = N3.frac (1107564082254) 1099511627776 := root129_rup_cert (1107564082254 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082E2LogUp = N3.frac (553782041127) (549755813888) := by simp only [q11EdgeS005G026082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1107564082254 : Int) * 549755813888 = (553782041127 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082E2LogArgument / pow2z q11EdgeS005G026082E2LogK)) = q11EdgeS005G026082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082E2LogY_exact : logCoordinate q11EdgeS005G026082E2LogDown = q11EdgeS005G026082E2LogY := by
  have hBridge1 : q11EdgeS005G026082E2LogDown = N3.frac (1107564082253) (1099511627776) := by simp only [q11EdgeS005G026082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1107564082253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (8052454477 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082E2LogDown - (1 : Rat)) = N3.frac (8052454477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1107564082253 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2207075710029 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082E2LogDown + (1 : Rat)) = N3.frac (2207075710029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8052454477 : Int) * 1099511627776 * (2207075710029 : Int) = (8052454477 : Int) * 1099511627776 * (2207075710029 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082E2LogDown - (1 : Rat)) / (q11EdgeS005G026082E2LogDown + (1 : Rat))) = N3.frac (8052454477) (2207075710029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082E2LogDown = ((q11EdgeS005G026082E2LogDown - (1 : Rat)) / (q11EdgeS005G026082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082E2LogDown = N3.frac (8052454477) (2207075710029) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8052454477 : Int) * 2207075710029 = (8052454477 : Int) * 2207075710029 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082E2LogDown = q11EdgeS005G026082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082E2LogH0 : Rat := ((351976536473460687192286258118793081975977009917625003228920736958922937422822236246289759036237527190815991639452330305236004 : Rat) / 351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795)
def q11EdgeS005G026082E2LogH1 : Rat := ((24085714714235832438149773500969743006870607420074909352949009972568915985729888348639848874919580921 : Rat) / 72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995)
def q11EdgeS005G026082E2LogH2 : Rat := ((2966722919365580642686194720276032723008238858664104078448501416616133669664 : Rat) / 14833473557114515675402731036541505336138706914890947731173618813445410626195)
def q11EdgeS005G026082E2LogH3 : Rat := ((87005128239741966391935218963300803289570101335565 : Rat) / 609029592160482929395781002264756440002275180326879)
def q11EdgeS005G026082E2LogH4 : Rat := ((1984577728370670252558556 : Rat) / 17861005029266719800996417)
def q11EdgeS005G026082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082E2LogP1 : Rat := ((64842023104157343529 : Rat) / 4871183189800014491180841)
def q11EdgeS005G026082E2LogP2 : Rat := ((4204487960240074740301390545018118173841 : Rat) / 23728425668590244002433026062263237922166565467281)
def q11EdgeS005G026082E2LogP3 : Rat := ((272627505459038308670611750690254750038760794504875178424889 : Rat) / 115585508237255966301839462622401340281600313622526865437716510234639563321)
def q11EdgeS005G026082E2LogP4 : Rat := ((17677719007803744310252282516503811801101545201094624070257015734913332696693281 : Rat) / 563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961)
def q11EdgeS005G026082E2LogP5 : Rat := ((1146259064332811819556445266673064191122545957070215103263093176315484440949364143279213031463128649 : Rat) / 2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201)
def q11EdgeS005G026082E2LogP6 : Rat := ((74325756732817962795293665655908191808196882652723431728385343674289902208808491011903462773679679793295503191014662321 : Rat) / 13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041)
theorem q11EdgeS005G026082E2LogH6_exact : hsum (q11EdgeS005G026082E2LogY ^ 2) 6 0 = q11EdgeS005G026082E2LogH6 := by
  have hBridge1 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge8 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082E2LogH5_exact : hsum (q11EdgeS005G026082E2LogY ^ 2) 5 1 = q11EdgeS005G026082E2LogH5 := by
  have hBridge1 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge8 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64842023104157343529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4871183189800014491180841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH6)) = q11EdgeS005G026082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 5 0 q11EdgeS005G026082E2LogH6 q11EdgeS005G026082E2LogH5 q11EdgeS005G026082E2LogH6_exact hBridge32
theorem q11EdgeS005G026082E2LogH4_exact : hsum (q11EdgeS005G026082E2LogY ^ 2) 4 2 = q11EdgeS005G026082E2LogH4 := by
  have hBridge1 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge8 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogH4 = N3.frac (1984577728370670252558556) (17861005029266719800996417) := by simp only [q11EdgeS005G026082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53583015087800159402989251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64842023104157343529 : Int) * (1 : Int) * (53583015087800159402989251 : Int) = (64842023104157343529 : Int) * 4871183189800014491180841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH5) = N3.frac (64842023104157343529) (53583015087800159402989251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53583015087800159402989251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17861005029266719800996417 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53583015087800159402989251 + (64842023104157343529 : Int) * 9) * (17861005029266719800996417 : Int) = (1984577728370670252558556 : Int) * 9 * 53583015087800159402989251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH5)) = N3.frac (1984577728370670252558556) (17861005029266719800996417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17861005029266719800996417 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17861005029266719800996417 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1984577728370670252558556 : Int) * 17861005029266719800996417 = (1984577728370670252558556 : Int) * 17861005029266719800996417 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH5)) = q11EdgeS005G026082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 4 1 q11EdgeS005G026082E2LogH5 q11EdgeS005G026082E2LogH4 q11EdgeS005G026082E2LogH5_exact hBridge32
theorem q11EdgeS005G026082E2LogH3_exact : hsum (q11EdgeS005G026082E2LogY ^ 2) 3 3 = q11EdgeS005G026082E2LogH3 := by
  have hBridge1 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge8 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogH3 = N3.frac (87005128239741966391935218963300803289570101335565) (609029592160482929395781002264756440002275180326879) := by simp only [q11EdgeS005G026082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E2LogH4 = N3.frac (1984577728370670252558556) (17861005029266719800996417) := by simp only [q11EdgeS005G026082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17861005029266719800996417 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87004227451497561342254428894965205714610740046697 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64842023104157343529 : Int) * (1984577728370670252558556 : Int) * (87004227451497561342254428894965205714610740046697 : Int) = (128684034915007097255724047942510708480184124 : Int) * 4871183189800014491180841 * 17861005029266719800996417 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH4) = N3.frac (128684034915007097255724047942510708480184124) (87004227451497561342254428894965205714610740046697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87004227451497561342254428894965205714610740046697 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (609029592160482929395781002264756440002275180326879 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87004227451497561342254428894965205714610740046697 + (128684034915007097255724047942510708480184124 : Int) * 7) * (609029592160482929395781002264756440002275180326879 : Int) = (87005128239741966391935218963300803289570101335565 : Int) * 7 * 87004227451497561342254428894965205714610740046697 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH4)) = N3.frac (87005128239741966391935218963300803289570101335565) (609029592160482929395781002264756440002275180326879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (609029592160482929395781002264756440002275180326879 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (609029592160482929395781002264756440002275180326879 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (87005128239741966391935218963300803289570101335565 : Int) * 609029592160482929395781002264756440002275180326879 = (87005128239741966391935218963300803289570101335565 : Int) * 609029592160482929395781002264756440002275180326879 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH4)) = q11EdgeS005G026082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 3 2 q11EdgeS005G026082E2LogH4 q11EdgeS005G026082E2LogH3 q11EdgeS005G026082E2LogH4_exact hBridge32
theorem q11EdgeS005G026082E2LogH2_exact : hsum (q11EdgeS005G026082E2LogY ^ 2) 2 4 = q11EdgeS005G026082E2LogH2 := by
  have hBridge1 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge8 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogH2 = N3.frac (2966722919365580642686194720276032723008238858664104078448501416616133669664) (14833473557114515675402731036541505336138706914890947731173618813445410626195) := by simp only [q11EdgeS005G026082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E2LogH3 = N3.frac (87005128239741966391935218963300803289570101335565) (609029592160482929395781002264756440002275180326879) := by simp only [q11EdgeS005G026082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (609029592160482929395781002264756440002275180326879 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2966694711422903135080546207308301067227741382978189546234723762689082125239 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64842023104157343529 : Int) * (87005128239741966391935218963300803289570101335565 : Int) * (2966694711422903135080546207308301067227741382978189546234723762689082125239 : Int) = (5641588535501521129702593546331156099495137182906442755530785410308885 : Int) * 4871183189800014491180841 * 609029592160482929395781002264756440002275180326879 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH3) = N3.frac (5641588535501521129702593546331156099495137182906442755530785410308885) (2966694711422903135080546207308301067227741382978189546234723762689082125239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2966694711422903135080546207308301067227741382978189546234723762689082125239 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14833473557114515675402731036541505336138706914890947731173618813445410626195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2966694711422903135080546207308301067227741382978189546234723762689082125239 + (5641588535501521129702593546331156099495137182906442755530785410308885 : Int) * 5) * (14833473557114515675402731036541505336138706914890947731173618813445410626195 : Int) = (2966722919365580642686194720276032723008238858664104078448501416616133669664 : Int) * 5 * 2966694711422903135080546207308301067227741382978189546234723762689082125239 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH3)) = N3.frac (2966722919365580642686194720276032723008238858664104078448501416616133669664) (14833473557114515675402731036541505336138706914890947731173618813445410626195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14833473557114515675402731036541505336138706914890947731173618813445410626195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14833473557114515675402731036541505336138706914890947731173618813445410626195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2966722919365580642686194720276032723008238858664104078448501416616133669664 : Int) * 14833473557114515675402731036541505336138706914890947731173618813445410626195 = (2966722919365580642686194720276032723008238858664104078448501416616133669664 : Int) * 14833473557114515675402731036541505336138706914890947731173618813445410626195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH3)) = q11EdgeS005G026082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 2 3 q11EdgeS005G026082E2LogH3 q11EdgeS005G026082E2LogH2 q11EdgeS005G026082E2LogH3_exact hBridge32
theorem q11EdgeS005G026082E2LogH1_exact : hsum (q11EdgeS005G026082E2LogY ^ 2) 1 5 = q11EdgeS005G026082E2LogH1 := by
  have hBridge1 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge8 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogH1 = N3.frac (24085714714235832438149773500969743006870607420074909352949009972568915985729888348639848874919580921) (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995) := by simp only [q11EdgeS005G026082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E2LogH2 = N3.frac (2966722919365580642686194720276032723008238858664104078448501416616133669664) (14833473557114515675402731036541505336138706914890947731173618813445410626195) := by simp only [q11EdgeS005G026082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14833473557114515675402731036541505336138706914890947731173618813445410626195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64842023104157343529 : Int) * (2966722919365580642686194720276032723008238858664104078448501416616133669664 : Int) * (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 : Int) = (192368316081136103709131569573435664999629655298606023028315499691726448965157273626976654004256 : Int) * 4871183189800014491180841 * 14833473557114515675402731036541505336138706914890947731173618813445410626195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH2) = N3.frac (192368316081136103709131569573435664999629655298606023028315499691726448965157273626976654004256) (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 + (192368316081136103709131569573435664999629655298606023028315499691726448965157273626976654004256 : Int) * 3) * (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 : Int) = (24085714714235832438149773500969743006870607420074909352949009972568915985729888348639848874919580921 : Int) * 3 * 72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH2)) = N3.frac (24085714714235832438149773500969743006870607420074909352949009972568915985729888348639848874919580921) (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24085714714235832438149773500969743006870607420074909352949009972568915985729888348639848874919580921 : Int) * 72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 = (24085714714235832438149773500969743006870607420074909352949009972568915985729888348639848874919580921 : Int) * 72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH2)) = q11EdgeS005G026082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 1 4 q11EdgeS005G026082E2LogH2 q11EdgeS005G026082E2LogH1 q11EdgeS005G026082E2LogH2_exact hBridge32
theorem q11EdgeS005G026082E2LogH0_exact : hsum (q11EdgeS005G026082E2LogY ^ 2) 0 6 = q11EdgeS005G026082E2LogH0 := by
  have hBridge1 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge8 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E2LogH0 = N3.frac (351976536473460687192286258118793081975977009917625003228920736958922937422822236246289759036237527190815991639452330305236004) (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795) := by simp only [q11EdgeS005G026082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E2LogH1 = N3.frac (24085714714235832438149773500969743006870607420074909352949009972568915985729888348639848874919580921) (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995) := by simp only [q11EdgeS005G026082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64842023104157343529 : Int) * (24085714714235832438149773500969743006870607420074909352949009972568915985729888348639848874919580921 : Int) * (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 : Int) = (1561766469980622336010805356776318202049639621357935198292473566857188160365072541042744741996154848393486125237311210209 : Int) * 4871183189800014491180841 * 72256567037759253906138193108200508713616823371258832240777944971207672777842769574098665694796729995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH1) = N3.frac (1561766469980622336010805356776318202049639621357935198292473566857188160365072541042744741996154848393486125237311210209) (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 + (1561766469980622336010805356776318202049639621357935198292473566857188160365072541042744741996154848393486125237311210209 : Int) * 1) * (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 : Int) = (351976536473460687192286258118793081975977009917625003228920736958922937422822236246289759036237527190815991639452330305236004 : Int) * 1 * 351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH1)) = N3.frac (351976536473460687192286258118793081975977009917625003228920736958922937422822236246289759036237527190815991639452330305236004) (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (351976536473460687192286258118793081975977009917625003228920736958922937422822236246289759036237527190815991639452330305236004 : Int) * 351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 = (351976536473460687192286258118793081975977009917625003228920736958922937422822236246289759036237527190815991639452330305236004 : Int) * 351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082E2LogY ^ 2) * q11EdgeS005G026082E2LogH1)) = q11EdgeS005G026082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 0 5 q11EdgeS005G026082E2LogH1 q11EdgeS005G026082E2LogH0 q11EdgeS005G026082E2LogH1_exact hBridge32
theorem q11EdgeS005G026082E2LogP0_exact : (q11EdgeS005G026082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082E2LogP0 := by
  have hBridge1 : q11EdgeS005G026082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082E2LogP1_exact : (q11EdgeS005G026082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082E2LogP1 := by
  have hBridge1 : q11EdgeS005G026082E2LogP1 = N3.frac (64842023104157343529) (4871183189800014491180841) := by simp only [q11EdgeS005G026082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge10 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (64842023104157343529 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 1 * 4871183189800014491180841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E2LogP0 * (q11EdgeS005G026082E2LogY ^ 2)) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (64842023104157343529 : Int) * 4871183189800014491180841 = (64842023104157343529 : Int) * 4871183189800014491180841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E2LogP0 * (q11EdgeS005G026082E2LogY ^ 2)) = q11EdgeS005G026082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 0 q11EdgeS005G026082E2LogP0 q11EdgeS005G026082E2LogP1 q11EdgeS005G026082E2LogP0_exact hBridge19
theorem q11EdgeS005G026082E2LogP2_exact : (q11EdgeS005G026082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082E2LogP2 := by
  have hBridge1 : q11EdgeS005G026082E2LogP2 = N3.frac (4204487960240074740301390545018118173841) (23728425668590244002433026062263237922166565467281) := by simp only [q11EdgeS005G026082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E2LogP1 = N3.frac (64842023104157343529) (4871183189800014491180841) := by simp only [q11EdgeS005G026082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge10 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge9.trans hBridge8
  have hInt11 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23728425668590244002433026062263237922166565467281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64842023104157343529 : Int) * (64842023104157343529 : Int) * (23728425668590244002433026062263237922166565467281 : Int) = (4204487960240074740301390545018118173841 : Int) * 4871183189800014491180841 * 4871183189800014491180841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E2LogP1 * (q11EdgeS005G026082E2LogY ^ 2)) = N3.frac (4204487960240074740301390545018118173841) (23728425668590244002433026062263237922166565467281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23728425668590244002433026062263237922166565467281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23728425668590244002433026062263237922166565467281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4204487960240074740301390545018118173841 : Int) * 23728425668590244002433026062263237922166565467281 = (4204487960240074740301390545018118173841 : Int) * 23728425668590244002433026062263237922166565467281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E2LogP1 * (q11EdgeS005G026082E2LogY ^ 2)) = q11EdgeS005G026082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 1 q11EdgeS005G026082E2LogP1 q11EdgeS005G026082E2LogP2 q11EdgeS005G026082E2LogP1_exact hBridge19
theorem q11EdgeS005G026082E2LogP3_exact : (q11EdgeS005G026082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082E2LogP3 := by
  have hBridge1 : q11EdgeS005G026082E2LogP3 = N3.frac (272627505459038308670611750690254750038760794504875178424889) (115585508237255966301839462622401340281600313622526865437716510234639563321) := by simp only [q11EdgeS005G026082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E2LogP2 = N3.frac (4204487960240074740301390545018118173841) (23728425668590244002433026062263237922166565467281) := by simp only [q11EdgeS005G026082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge10 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge9.trans hBridge8
  have hInt11 : (23728425668590244002433026062263237922166565467281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (115585508237255966301839462622401340281600313622526865437716510234639563321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4204487960240074740301390545018118173841 : Int) * (64842023104157343529 : Int) * (115585508237255966301839462622401340281600313622526865437716510234639563321 : Int) = (272627505459038308670611750690254750038760794504875178424889 : Int) * 23728425668590244002433026062263237922166565467281 * 4871183189800014491180841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E2LogP2 * (q11EdgeS005G026082E2LogY ^ 2)) = N3.frac (272627505459038308670611750690254750038760794504875178424889) (115585508237255966301839462622401340281600313622526865437716510234639563321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115585508237255966301839462622401340281600313622526865437716510234639563321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (115585508237255966301839462622401340281600313622526865437716510234639563321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (272627505459038308670611750690254750038760794504875178424889 : Int) * 115585508237255966301839462622401340281600313622526865437716510234639563321 = (272627505459038308670611750690254750038760794504875178424889 : Int) * 115585508237255966301839462622401340281600313622526865437716510234639563321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E2LogP2 * (q11EdgeS005G026082E2LogY ^ 2)) = q11EdgeS005G026082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 2 q11EdgeS005G026082E2LogP2 q11EdgeS005G026082E2LogP3 q11EdgeS005G026082E2LogP2_exact hBridge19
theorem q11EdgeS005G026082E2LogP4_exact : (q11EdgeS005G026082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082E2LogP4 := by
  have hBridge1 : q11EdgeS005G026082E2LogP4 = N3.frac (17677719007803744310252282516503811801101545201094624070257015734913332696693281) (563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961) := by simp only [q11EdgeS005G026082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E2LogP3 = N3.frac (272627505459038308670611750690254750038760794504875178424889) (115585508237255966301839462622401340281600313622526865437716510234639563321) := by simp only [q11EdgeS005G026082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge10 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge9.trans hBridge8
  have hInt11 : (115585508237255966301839462622401340281600313622526865437716510234639563321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (272627505459038308670611750690254750038760794504875178424889 : Int) * (64842023104157343529 : Int) * (563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961 : Int) = (17677719007803744310252282516503811801101545201094624070257015734913332696693281 : Int) * 115585508237255966301839462622401340281600313622526865437716510234639563321 * 4871183189800014491180841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E2LogP3 * (q11EdgeS005G026082E2LogY ^ 2)) = N3.frac (17677719007803744310252282516503811801101545201094624070257015734913332696693281) (563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17677719007803744310252282516503811801101545201094624070257015734913332696693281 : Int) * 563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961 = (17677719007803744310252282516503811801101545201094624070257015734913332696693281 : Int) * 563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E2LogP3 * (q11EdgeS005G026082E2LogY ^ 2)) = q11EdgeS005G026082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 3 q11EdgeS005G026082E2LogP3 q11EdgeS005G026082E2LogP4 q11EdgeS005G026082E2LogP3_exact hBridge19
theorem q11EdgeS005G026082E2LogP5_exact : (q11EdgeS005G026082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082E2LogP5 := by
  have hBridge1 : q11EdgeS005G026082E2LogP5 = N3.frac (1146259064332811819556445266673064191122545957070215103263093176315484440949364143279213031463128649) (2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201) := by simp only [q11EdgeS005G026082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E2LogP4 = N3.frac (17677719007803744310252282516503811801101545201094624070257015734913332696693281) (563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961) := by simp only [q11EdgeS005G026082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge10 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge9.trans hBridge8
  have hInt11 : (563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17677719007803744310252282516503811801101545201094624070257015734913332696693281 : Int) * (64842023104157343529 : Int) * (2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201 : Int) = (1146259064332811819556445266673064191122545957070215103263093176315484440949364143279213031463128649 : Int) * 563038184709812368099778128115848119846364857438380510967100869905514333333839762915054537881532961 * 4871183189800014491180841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E2LogP4 * (q11EdgeS005G026082E2LogY ^ 2)) = N3.frac (1146259064332811819556445266673064191122545957070215103263093176315484440949364143279213031463128649) (2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1146259064332811819556445266673064191122545957070215103263093176315484440949364143279213031463128649 : Int) * 2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201 = (1146259064332811819556445266673064191122545957070215103263093176315484440949364143279213031463128649 : Int) * 2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E2LogP4 * (q11EdgeS005G026082E2LogY ^ 2)) = q11EdgeS005G026082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 4 q11EdgeS005G026082E2LogP4 q11EdgeS005G026082E2LogP5 q11EdgeS005G026082E2LogP4_exact hBridge19
theorem q11EdgeS005G026082E2LogP6_exact : (q11EdgeS005G026082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082E2LogP6 := by
  have hBridge1 : q11EdgeS005G026082E2LogP6 = N3.frac (74325756732817962795293665655908191808196882652723431728385343674289902208808491011903462773679679793295503191014662321) (13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041) := by simp only [q11EdgeS005G026082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E2LogP5 = N3.frac (1146259064332811819556445266673064191122545957070215103263093176315484440949364143279213031463128649) (2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201) := by simp only [q11EdgeS005G026082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge10 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge9.trans hBridge8
  have hInt11 : (2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1146259064332811819556445266673064191122545957070215103263093176315484440949364143279213031463128649 : Int) * (64842023104157343529 : Int) * (13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041 : Int) = (74325756732817962795293665655908191808196882652723431728385343674289902208808491011903462773679679793295503191014662321 : Int) * 2742662140573953557687924005039763420709934755413015417873161905080696729101261333821418568505159982098448816779172153200201 * 4871183189800014491180841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E2LogP5 * (q11EdgeS005G026082E2LogY ^ 2)) = N3.frac (74325756732817962795293665655908191808196882652723431728385343674289902208808491011903462773679679793295503191014662321) (13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74325756732817962795293665655908191808196882652723431728385343674289902208808491011903462773679679793295503191014662321 : Int) * 13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041 = (74325756732817962795293665655908191808196882652723431728385343674289902208808491011903462773679679793295503191014662321 : Int) * 13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E2LogP5 * (q11EdgeS005G026082E2LogY ^ 2)) = q11EdgeS005G026082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2LogY ^ 2) 5 q11EdgeS005G026082E2LogP5 q11EdgeS005G026082E2LogP6 q11EdgeS005G026082E2LogP5_exact hBridge19
def q11EdgeS005G026082E2LogPositive : QI := ⟨((1532269880491 : Rat) / 1099511627776), ((1532269880493 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082E2LogPositive_exact : logPos q11EdgeS005G026082E2LogArgument q11EdgeS005G026082E2LogK = q11EdgeS005G026082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082E2LogArgument q11EdgeS005G026082E2LogK q11EdgeS005G026082E2LogDown q11EdgeS005G026082E2LogUp q11EdgeS005G026082E2LogY q11EdgeS005G026082E2LogH0 q11EdgeS005G026082E2LogP6 q11EdgeS005G026082E2LogPositive
    q11EdgeS005G026082E2LogDown_exact q11EdgeS005G026082E2LogUp_exact q11EdgeS005G026082E2LogY_exact q11EdgeS005G026082E2LogH0_exact q11EdgeS005G026082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E2LogDown = N3.frac (1107564082253) (1099511627776) := by simp only [q11EdgeS005G026082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082E2LogUp = N3.frac (553782041127) (549755813888) := by simp only [q11EdgeS005G026082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082E2LogY = N3.frac (8052454477) (2207075710029) := by simp only [q11EdgeS005G026082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082E2LogH0 = N3.frac (351976536473460687192286258118793081975977009917625003228920736958922937422822236246289759036237527190815991639452330305236004) (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795) := by simp only [q11EdgeS005G026082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082E2LogP6 = N3.frac (74325756732817962795293665655908191808196882652723431728385343674289902208808491011903462773679679793295503191014662321) (13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041) := by simp only [q11EdgeS005G026082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1107564082253 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2207075710029 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2207075710029 ≤ (8052454477 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G026082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8052454477 : Int) * (351976536473460687192286258118793081975977009917625003228920736958922937422822236246289759036237527190815991639452330305236004 : Int) * (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 : Int) = (2834275036924672302265022039054252950794084079960252858457862244203018372548395758236587644790602081063095465160302486994480436951389908 : Int) * 2207075710029 * 351974974706990706569950247313436305657774960278003645293722444485356080234661871173748716291495531035967598153327092994025795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0) = N3.frac (2834275036924672302265022039054252950794084079960252858457862244203018372548395758236587644790602081063095465160302486994480436951389908) (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2834275036924672302265022039054252950794084079960252858457862244203018372548395758236587644790602081063095465160302486994480436951389908 : Int) * (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 : Int) = (5668550073849344604530044078108505901588168159920505716915724488406036745096791516473175289581204162126190930320604973988960873902779816 : Int) * 1 * 776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) = N3.frac (5668550073849344604530044078108505901588168159920505716915724488406036745096791516473175289581204162126190930320604973988960873902779816) (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29486552926546662821451694824143502039843281580998236267582474568456394710522727174251190598019080445286310786946786000649239594850705500421765327536952382032189 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8052454477 : Int) * (74325756732817962795293665655908191808196882652723431728385343674289902208808491011903462773679679793295503191014662321 : Int) * (29486552926546662821451694824143502039843281580998236267582474568456394710522727174251190598019080445286310786946786000649239594850705500421765327536952382032189 : Int) = (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117 : Int) * 2207075710029 * 13360009714464766838348384789134124846563778258629780624101114741712898640442675667740620009657304626403708168570745796373558914639984095469568549041 := by decide +kernel
  have hBridge31 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) = N3.frac (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117) (29486552926546662821451694824143502039843281580998236267582474568456394710522727174251190598019080445286310786946786000649239594850705500421765327536952382032189) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2207075710029 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (8052454477 : Int) * (8052454477 : Int) * (4871183189800014491180841 : Int) = (64842023104157343529 : Int) * 2207075710029 * 2207075710029 := by decide +kernel
  have hBridge36 : (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) = N3.frac (64842023104157343529) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G026082E2LogY ^ 2) = (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogY) := pow_two q11EdgeS005G026082E2LogY
  have hBridge38 : (q11EdgeS005G026082E2LogY ^ 2) = N3.frac (64842023104157343529) (4871183189800014491180841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4871183189800014491180841 - (64842023104157343529 : Int) * 1) * (4871183189800014491180841 : Int) = (4871118347776910333837312 : Int) * 1 * 4871183189800014491180841 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2)) = N3.frac (4871118347776910333837312) (4871183189800014491180841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29486552926546662821451694824143502039843281580998236267582474568456394710522727174251190598019080445286310786946786000649239594850705500421765327536952382032189 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4871183189800014491180841 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (29486160420727926903100865452034520525472082499054577653046483366557770920311667944534376123720385169157493964518817457440000158981276440055046368711650886811648 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4871118347776910333837312 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117 : Int) * 4871183189800014491180841 * (29486160420727926903100865452034520525472082499054577653046483366557770920311667944534376123720385169157493964518817457440000158981276440055046368711650886811648 : Int) = (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117 : Int) * 29486552926546662821451694824143502039843281580998236267582474568456394710522727174251190598019080445286310786946786000649239594850705500421765327536952382032189 * (4871118347776910333837312 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))) = N3.frac (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117) (29486160420727926903100865452034520525472082499054577653046483366557770920311667944534376123720385169157493964518817457440000158981276440055046368711650886811648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (29486160420727926903100865452034520525472082499054577653046483366557770920311667944534376123720385169157493964518817457440000158981276440055046368711650886811648 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117 : Int) * (14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824 : Int) = (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117 : Int) * 1 * 29486160420727926903100865452034520525472082499054577653046483366557770920311667944534376123720385169157493964518817457440000158981276440055046368711650886811648 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2)))) = N3.frac (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117) (14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G026082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G026082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G026082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G026082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((553782041127 : Int) * 1099511627776 - (1107564082253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G026082E2LogUp - q11EdgeS005G026082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1107564082253 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1107564082253 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1107564082253 : Int) = (1 : Int) * 1099511627776 * (1107564082253 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G026082E2LogUp - q11EdgeS005G026082E2LogDown) / q11EdgeS005G026082E2LogDown) = N3.frac (1) (1107564082253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5668550073849344604530044078108505901588168159920505716915724488406036745096791516473175289581204162126190930320604973988960873902779816 : Int) * 14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824 - (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117 : Int) * 776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055) * (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) = (41418267405029553820949356394117340317644736673287047523633351386631535614484075717494429552416194306941788244097439250893444800030768076737998239130223482411843 : Int) * 776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 * 14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) = N3.frac (41418267405029553820949356394117340317644736673287047523633351386631535614484075717494429552416194306941788244097439250893444800030768076737998239130223482411843) (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G026082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((41418267405029553820949356394117340317644736673287047523633351386631535614484075717494429552416194306941788244097439250893444800030768076737998239130223482411843 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240) * (541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 : Int) = (754370128388773696373763403396070841930686755672565969710032016182143350985985601649674511627437650387989987652349842951816942214702025102188812874378526176656940836066171009491 : Int) * 5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) + ((q11EdgeS005G026082E2LogK : Rat) * L2.lo)) = N3.frac (754370128388773696373763403396070841930686755672565969710032016182143350985985601649674511627437650387989987652349842951816942214702025102188812874378526176656940836066171009491) (541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5668550073849344604530044078108505901588168159920505716915724488406036745096791516473175289581204162126190930320604973988960873902779816 : Int) * 14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824 + (598504772559592897336981912540659060626889713014366434064040408651219352837212122284416299103719775315448809254453803779379661117 : Int) * 776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055) * (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) = (41418267405029553820949356394578188992515623204236523596289658863314240693505137871723740667077633208626441578256439801203309027023663659863927668040345821471933 : Int) * 776835417213870829932777337244506584021500340339872166667292728418970806276808642257535175634679778895488592631292142978471992954766198055 * 14743080210363963451550432726017260262736041249527288826523241683278885460155833972267188061860192584578746982259408728720000079490638220027523184355825443405824 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) = N3.frac (41418267405029553820949356394578188992515623204236523596289658863314240693505137871723740667077633208626441578256439801203309027023663659863927668040345821471933) (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1107564082253 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((41418267405029553820949356394578188992515623204236523596289658863314240693505137871723740667077633208626441578256439801203309027023663659863927668040345821471933 : Int) * 1107564082253 + (1 : Int) * 5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240) * (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) = (41418267410154391265518583636249341440897245272505098504622643921602906674563323188491962836799914970808430483915782404404537325746418079257458386206080952526013 : Int) * 5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 * 1107564082253 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) + ((q11EdgeS005G026082E2LogUp - q11EdgeS005G026082E2LogDown) / q11EdgeS005G026082E2LogDown)) = N3.frac (41418267410154391265518583636249341440897245272505098504622643921602906674563323188491962836799914970808430483915782404404537325746418079257458386206080952526013) (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G026082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((41418267410154391265518583636249341440897245272505098504622643921602906674563323188491962836799914970808430483915782404404537325746418079257458386206080952526013 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240) * (541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 : Int) = (754370128389262438959510301952218632170111112304631870644565711812894711255198528854485824788210328078735568043990572039993357438973360200801966351883604387443318061174697772589 : Int) * 5676085880990125928846916599516645201153375881068006198211448048062370902159996079322867403816174145062817588169872360557200030603895714710596425976992795711242240 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) + ((q11EdgeS005G026082E2LogUp - q11EdgeS005G026082E2LogDown) / q11EdgeS005G026082E2LogDown)) + ((q11EdgeS005G026082E2LogK : Rat) * L2.hi)) = N3.frac (754370128389262438959510301952218632170111112304631870644565711812894711255198528854485824788210328078735568043990572039993357438973360200801966351883604387443318061174697772589) (541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1532269880491 : Int) * 541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 ≤ (754370128388773696373763403396070841930686755672565969710032016182143350985985601649674511627437650387989987652349842951816942214702025102188812874378526176656940836066171009491 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (754370128388773696373763403396070841930686755672565969710032016182143350985985601649674511627437650387989987652349842951816942214702025102188812874378526176656940836066171009491 : Int) * 1099511627776 < ((1532269880491 : Int)+1) * 541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) + ((q11EdgeS005G026082E2LogK : Rat) * L2.lo))) = N3.frac (1532269880491) 1099511627776 := root129_rdn_cert (1532269880491 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1532269880493 : Int)-1) * 541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 < (754370128389262438959510301952218632170111112304631870644565711812894711255198528854485824788210328078735568043990572039993357438973360200801966351883604387443318061174697772589 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (754370128389262438959510301952218632170111112304631870644565711812894711255198528854485824788210328078735568043990572039993357438973360200801966351883604387443318061174697772589 : Int) * 1099511627776 ≤ (1532269880493 : Int) * 541313732241642563709918651534714241137826526743698711224694065862881746498107536251341572171800055032998808686244236045570376453771182509479181859683303424000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) + ((q11EdgeS005G026082E2LogUp - q11EdgeS005G026082E2LogDown) / q11EdgeS005G026082E2LogDown)) + ((q11EdgeS005G026082E2LogK : Rat) * L2.hi))) = N3.frac (1532269880493) 1099511627776 := root129_rup_cert (1532269880493 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G026082E2LogPositive.lo = N3.frac (1532269880491) (1099511627776) := by simp only [q11EdgeS005G026082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G026082E2LogPositive.hi = N3.frac (1532269880493) (1099511627776) := by simp only [q11EdgeS005G026082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1532269880491 : Int) * 1099511627776 = (1532269880491 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) + ((q11EdgeS005G026082E2LogK : Rat) * L2.lo))) = q11EdgeS005G026082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1532269880493 : Int) * 1099511627776 = (1532269880493 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E2LogY * q11EdgeS005G026082E2LogP6) / ((1 : Rat) - (q11EdgeS005G026082E2LogY ^ 2))))) + ((q11EdgeS005G026082E2LogUp - q11EdgeS005G026082E2LogDown) / q11EdgeS005G026082E2LogDown)) + ((q11EdgeS005G026082E2LogK : Rat) * L2.hi))) = q11EdgeS005G026082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G026082E2LogValue : QI := ⟨((1532269880491 : Rat) / 1099511627776), ((1532269880493 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082E2LogValue_exact : logI q11EdgeS005G026082E2LogArgument = q11EdgeS005G026082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082E2LogArgument q11EdgeS005G026082E2LogK q11EdgeS005G026082E2LogPositive q11EdgeS005G026082E2LogValue q11EdgeS005G026082E2LogK_exact q11EdgeS005G026082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E2LogArgument = N3.frac (562157280398993745208292342376732843849449921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (562157280398993745208292342376732843849449921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082E2LogPositive.lo = N3.frac (1532269880491) (1099511627776) := by simp only [q11EdgeS005G026082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082E2LogPositive.hi = N3.frac (1532269880493) (1099511627776) := by simp only [q11EdgeS005G026082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082E2LogValue.lo = N3.frac (1532269880491) (1099511627776) := by simp only [q11EdgeS005G026082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082E2LogValue.hi = N3.frac (1532269880493) (1099511627776) := by simp only [q11EdgeS005G026082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1532269880491 : Int) * 1099511627776 = (1532269880491 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082E2LogPositive.lo = q11EdgeS005G026082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1532269880493 : Int) * 1099511627776 = (1532269880493 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082E2LogPositive.hi = q11EdgeS005G026082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082E2AtanMagnitude : Rat := ((22201884166187453210911 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082E2AtanReduced : Rat := ((8320674243725000000000 : Rat) / 22201884166187453210911)
def q11EdgeS005G026082E2AtanRatio : Rat := ((11080812808712546789089 : Rat) / 97128210908474812843644)
def q11EdgeS005G026082E2AtanDown : Rat := ((125437114659 : Rat) / 1099511627776)
def q11EdgeS005G026082E2AtanUp : Rat := ((31359278665 : Rat) / 274877906944)
def q11EdgeS005G026082E2AtanIndex : Nat := 1
theorem q11EdgeS005G026082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082E2AtanArgument = q11EdgeS005G026082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082E2AtanArgument = N3.frac (-22201884166187453210911) (8320674243725000000000) := by simp only [q11EdgeS005G026082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-22201884166187453210911 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082E2AtanArgument) = N3.frac (22201884166187453210911) (8320674243725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-22201884166187453210911) (8320674243725000000000))
  have hBridge8 : q11EdgeS005G026082E2AtanMagnitude = N3.frac (22201884166187453210911) (8320674243725000000000) := by simp only [q11EdgeS005G026082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22201884166187453210911 : Int) * 8320674243725000000000 = (22201884166187453210911 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082E2AtanArgument) = q11EdgeS005G026082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082E2AtanMagnitude = q11EdgeS005G026082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G026082E2AtanMagnitude = N3.frac (22201884166187453210911) (8320674243725000000000) := by simp only [q11EdgeS005G026082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8320674243725000000000 < (22201884166187453210911 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8320674243725000000000 * (22201884166187453210911 : Int) = (8320674243725000000000 : Int) * 1 * (22201884166187453210911 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082E2AtanMagnitude) = N3.frac (8320674243725000000000) (22201884166187453210911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082E2AtanReduced = N3.frac (8320674243725000000000) (22201884166187453210911) := by simp only [q11EdgeS005G026082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8320674243725000000000 : Int) * 22201884166187453210911 = (8320674243725000000000 : Int) * 22201884166187453210911 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082E2AtanMagnitude) = q11EdgeS005G026082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082E2AtanIndex_exact : atIdx q11EdgeS005G026082E2AtanReduced = q11EdgeS005G026082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G026082E2AtanReduced = N3.frac (8320674243725000000000) (22201884166187453210911) := by simp only [q11EdgeS005G026082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (22201884166187453210911 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 22201884166187453210911 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (22201884166187453210911 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8320674243725000000000 : Int) * 8 < (3 : Int) * 22201884166187453210911 := by decide +kernel
  have hBridge25 : q11EdgeS005G026082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G026082E2AtanIndex]
theorem q11EdgeS005G026082E2AtanRatio_exact : (q11EdgeS005G026082E2AtanReduced - (q11EdgeS005G026082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082E2AtanReduced * ((q11EdgeS005G026082E2AtanIndex : Rat) / 4)) = q11EdgeS005G026082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G026082E2AtanReduced = N3.frac (8320674243725000000000) (22201884166187453210911) := by simp only [q11EdgeS005G026082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G026082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G026082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88807536664749812843644 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8320674243725000000000 : Int) * 4 - (1 : Int) * 22201884166187453210911) * (88807536664749812843644 : Int) = (11080812808712546789089 : Int) * 22201884166187453210911 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082E2AtanReduced - ((q11EdgeS005G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (11080812808712546789089) (88807536664749812843644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8320674243725000000000 : Int) * (1 : Int) * (22201884166187453210911 : Int) = (2080168560931250000000 : Int) * 22201884166187453210911 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082E2AtanReduced * ((q11EdgeS005G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2080168560931250000000) (22201884166187453210911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 22201884166187453210911 + (2080168560931250000000 : Int) * 1) * (22201884166187453210911 : Int) = (24282052727118703210911 : Int) * 1 * 22201884166187453210911 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082E2AtanReduced * ((q11EdgeS005G026082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24282052727118703210911) (22201884166187453210911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (88807536664749812843644 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (22201884166187453210911 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97128210908474812843644 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24282052727118703210911 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (11080812808712546789089 : Int) * 22201884166187453210911 * (97128210908474812843644 : Int) = (11080812808712546789089 : Int) * 88807536664749812843644 * (24282052727118703210911 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082E2AtanReduced - ((q11EdgeS005G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082E2AtanReduced * ((q11EdgeS005G026082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11080812808712546789089) (97128210908474812843644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082E2AtanRatio = N3.frac (11080812808712546789089) (97128210908474812843644) := by simp only [q11EdgeS005G026082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (97128210908474812843644 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (97128210908474812843644 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (11080812808712546789089 : Int) * 97128210908474812843644 = (11080812808712546789089 : Int) * 97128210908474812843644 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082E2AtanReduced - ((q11EdgeS005G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082E2AtanReduced * ((q11EdgeS005G026082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082E2AtanDown_exact : rdn q11EdgeS005G026082E2AtanRatio = q11EdgeS005G026082E2AtanDown := by
  have hBridge1 : q11EdgeS005G026082E2AtanRatio = N3.frac (11080812808712546789089) (97128210908474812843644) := by simp only [q11EdgeS005G026082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (97128210908474812843644 : Nat) := by decide +kernel
  have hInt3 : (125437114659 : Int) * 97128210908474812843644 ≤ (11080812808712546789089 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (11080812808712546789089 : Int) * 1099511627776 < ((125437114659 : Int)+1) * 97128210908474812843644 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082E2AtanRatio) = N3.frac (125437114659) 1099511627776 := root129_rdn_cert (125437114659 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125437114659 : Int) * 1099511627776 = (125437114659 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082E2AtanRatio) = q11EdgeS005G026082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082E2AtanUp_exact : rup q11EdgeS005G026082E2AtanRatio = q11EdgeS005G026082E2AtanUp := by
  have hBridge1 : q11EdgeS005G026082E2AtanRatio = N3.frac (11080812808712546789089) (97128210908474812843644) := by simp only [q11EdgeS005G026082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (97128210908474812843644 : Nat) := by decide +kernel
  have hInt3 : ((125437114660 : Int)-1) * 97128210908474812843644 < (11080812808712546789089 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (11080812808712546789089 : Int) * 1099511627776 ≤ (125437114660 : Int) * 97128210908474812843644 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082E2AtanRatio) = N3.frac (125437114660) 1099511627776 := root129_rup_cert (125437114660 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082E2AtanUp = N3.frac (31359278665) (274877906944) := by simp only [q11EdgeS005G026082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125437114660 : Int) * 274877906944 = (31359278665 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082E2AtanRatio) = q11EdgeS005G026082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082E2AtanH0 : Rat := ((989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G026082E2AtanH1 : Rat := ((815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G026082E2AtanH2 : Rat := ((134795113522397931028721944287351640208497616119702316817465309356769040277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G026082E2AtanH3 : Rat := ((15915508901250180770878440091368344745356896115895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G026082E2AtanH4 : Rat := ((13156573788155144907591407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082E2AtanP1 : Rat := ((15734469733975112686281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082E2AtanP2 : Rat := ((247573537809378853387056282416892147925610961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082E2AtanP3 : Rat := ((3895438337594814789654275743498377696443357490882741938938847926041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082E2AtanP4 : Rat := ((61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082E2AtanP5 : Rat := ((964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082E2AtanP6 : Rat := ((15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082E2AtanH6_exact : hsum (-q11EdgeS005G026082E2AtanDown ^ 2) 6 0 = q11EdgeS005G026082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge8 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (-15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082E2AtanH5_exact : hsum (-q11EdgeS005G026082E2AtanDown ^ 2) 5 1 = q11EdgeS005G026082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge8 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (-15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-15734469733975112686281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH6)) = q11EdgeS005G026082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E2AtanDown ^ 2) 5 0 q11EdgeS005G026082E2AtanH6 q11EdgeS005G026082E2AtanH5 q11EdgeS005G026082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e03e17875ce22d7d : q11EdgeS005G026082E2AtanH4 = N3.frac (13156573788155144907591407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanH4_exact : hsum (-q11EdgeS005G026082E2AtanDown ^ 2) 4 2 = q11EdgeS005G026082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge8 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (-15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E2AtanH4 = N3.frac (13156573788155144907591407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e03e17875ce22d7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15734469733975112686281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15734469733975112686281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH5) = N3.frac (-15734469733975112686281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15734469733975112686281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13156573788155144907591407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH5)) = N3.frac (13156573788155144907591407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13156573788155144907591407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13156573788155144907591407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH5)) = q11EdgeS005G026082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E2AtanDown ^ 2) 4 1 q11EdgeS005G026082E2AtanH5 q11EdgeS005G026082E2AtanH4 q11EdgeS005G026082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_966e99e3d5c33c6b : q11EdgeS005G026082E2AtanH3 = N3.frac (15915508901250180770878440091368344745356896115895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanH3_exact : hsum (-q11EdgeS005G026082E2AtanDown ^ 2) 3 3 = q11EdgeS005G026082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge8 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (-15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E2AtanH3 = N3.frac (15915508901250180770878440091368344745356896115895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_966e99e3d5c33c6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E2AtanH4 = N3.frac (13156573788155144907591407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e03e17875ce22d7d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15734469733975112686281 : Int) * (13156573788155144907591407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-23001301341393047051727581215824067265480265263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH4) = N3.frac (-23001301341393047051727581215824067265480265263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-23001301341393047051727581215824067265480265263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15915508901250180770878440091368344745356896115895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH4)) = N3.frac (15915508901250180770878440091368344745356896115895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15915508901250180770878440091368344745356896115895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15915508901250180770878440091368344745356896115895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH4)) = q11EdgeS005G026082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E2AtanDown ^ 2) 3 2 q11EdgeS005G026082E2AtanH4 q11EdgeS005G026082E2AtanH3 q11EdgeS005G026082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e64e60c13452900f : q11EdgeS005G026082E2AtanH2 = N3.frac (134795113522397931028721944287351640208497616119702316817465309356769040277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanH2_exact : hsum (-q11EdgeS005G026082E2AtanDown ^ 2) 2 4 = q11EdgeS005G026082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge8 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (-15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E2AtanH2 = N3.frac (134795113522397931028721944287351640208497616119702316817465309356769040277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e64e60c13452900f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E2AtanH3 = N3.frac (15915508901250180770878440091368344745356896115895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_966e99e3d5c33c6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15734469733975112686281 : Int) * (15915508901250180770878440091368344745356896115895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-250422093107532469838392653970617102043728787944068591579673628552536495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH3) = N3.frac (-250422093107532469838392653970617102043728787944068591579673628552536495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-250422093107532469838392653970617102043728787944068591579673628552536495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134795113522397931028721944287351640208497616119702316817465309356769040277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH3)) = N3.frac (134795113522397931028721944287351640208497616119702316817465309356769040277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134795113522397931028721944287351640208497616119702316817465309356769040277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134795113522397931028721944287351640208497616119702316817465309356769040277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH3)) = q11EdgeS005G026082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E2AtanDown ^ 2) 2 3 q11EdgeS005G026082E2AtanH3 q11EdgeS005G026082E2AtanH2 q11EdgeS005G026082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2d9c3133a49ea304 : q11EdgeS005G026082E2AtanH1 = N3.frac (815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanH1_exact : hsum (-q11EdgeS005G026082E2AtanDown ^ 2) 1 5 = q11EdgeS005G026082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge8 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (-15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E2AtanH1 = N3.frac (815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d9c3133a49ea304
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E2AtanH2 = N3.frac (134795113522397931028721944287351640208497616119702316817465309356769040277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e64e60c13452900f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15734469733975112686281 : Int) * (134795113522397931028721944287351640208497616119702316817465309356769040277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2120929634005909688597624780648300254448764230293068530312052449653502083454322179116399754339837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH2) = N3.frac (-2120929634005909688597624780648300254448764230293068530312052449653502083454322179116399754339837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2120929634005909688597624780648300254448764230293068530312052449653502083454322179116399754339837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH2)) = N3.frac (815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH2)) = q11EdgeS005G026082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E2AtanDown ^ 2) 1 4 q11EdgeS005G026082E2AtanH2 q11EdgeS005G026082E2AtanH1 q11EdgeS005G026082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_032bfb1cb9a8d321 : q11EdgeS005G026082E2AtanH0 = N3.frac (989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanH0_exact : hsum (-q11EdgeS005G026082E2AtanDown ^ 2) 0 6 = q11EdgeS005G026082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge8 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (-15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E2AtanH0 = N3.frac (989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_032bfb1cb9a8d321
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E2AtanH1 = N3.frac (815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d9c3133a49ea304
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15734469733975112686281 : Int) * (815992219927532652656290482533332663358694948416432110838674861662594088175183645221491204207562249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4279734962536308780715845851186901692617798503909814872949734233099872039613106150209858845114012137990453023838971935323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH1) = N3.frac (-4279734962536308780715845851186901692617798503909814872949734233099872039613106150209858845114012137990453023838971935323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4279734962536308780715845851186901692617798503909814872949734233099872039613106150209858845114012137990453023838971935323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH1)) = N3.frac (989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082E2AtanDown ^ 2)) * q11EdgeS005G026082E2AtanH1)) = q11EdgeS005G026082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E2AtanDown ^ 2) 0 5 q11EdgeS005G026082E2AtanH1 q11EdgeS005G026082E2AtanH0 q11EdgeS005G026082E2AtanH1_exact hBridge33
theorem q11EdgeS005G026082E2AtanP0_exact : (q11EdgeS005G026082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G026082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6a4a3bd564972e2 : q11EdgeS005G026082E2AtanP1 = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanP1_exact : (q11EdgeS005G026082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G026082E2AtanP1 = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6a4a3bd564972e2
  have hBridge2 : q11EdgeS005G026082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge10 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15734469733975112686281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E2AtanP0 * (q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15734469733975112686281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15734469733975112686281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E2AtanP0 * (q11EdgeS005G026082E2AtanDown ^ 2)) = q11EdgeS005G026082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2AtanDown ^ 2) 0 q11EdgeS005G026082E2AtanP0 q11EdgeS005G026082E2AtanP1 q11EdgeS005G026082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_55305f224dec5af3 : q11EdgeS005G026082E2AtanP2 = N3.frac (247573537809378853387056282416892147925610961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanP2_exact : (q11EdgeS005G026082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G026082E2AtanP2 = N3.frac (247573537809378853387056282416892147925610961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55305f224dec5af3
  have hBridge2 : q11EdgeS005G026082E2AtanP1 = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6a4a3bd564972e2
  have hBridge3 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge10 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15734469733975112686281 : Int) * (15734469733975112686281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (247573537809378853387056282416892147925610961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E2AtanP1 * (q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (247573537809378853387056282416892147925610961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247573537809378853387056282416892147925610961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (247573537809378853387056282416892147925610961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E2AtanP1 * (q11EdgeS005G026082E2AtanDown ^ 2)) = q11EdgeS005G026082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2AtanDown ^ 2) 1 q11EdgeS005G026082E2AtanP1 q11EdgeS005G026082E2AtanP2 q11EdgeS005G026082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d0ddbb79fb587cc : q11EdgeS005G026082E2AtanP3 = N3.frac (3895438337594814789654275743498377696443357490882741938938847926041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanP3_exact : (q11EdgeS005G026082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G026082E2AtanP3 = N3.frac (3895438337594814789654275743498377696443357490882741938938847926041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d0ddbb79fb587cc
  have hBridge2 : q11EdgeS005G026082E2AtanP2 = N3.frac (247573537809378853387056282416892147925610961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55305f224dec5af3
  have hBridge3 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge10 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247573537809378853387056282416892147925610961 : Int) * (15734469733975112686281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3895438337594814789654275743498377696443357490882741938938847926041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E2AtanP2 * (q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (3895438337594814789654275743498377696443357490882741938938847926041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3895438337594814789654275743498377696443357490882741938938847926041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3895438337594814789654275743498377696443357490882741938938847926041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E2AtanP2 * (q11EdgeS005G026082E2AtanDown ^ 2)) = q11EdgeS005G026082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2AtanDown ^ 2) 2 q11EdgeS005G026082E2AtanP2 q11EdgeS005G026082E2AtanP3 q11EdgeS005G026082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c05108c3726886c : q11EdgeS005G026082E2AtanP4 = N3.frac (61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanP4_exact : (q11EdgeS005G026082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G026082E2AtanP4 = N3.frac (61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c05108c3726886c
  have hBridge2 : q11EdgeS005G026082E2AtanP3 = N3.frac (3895438337594814789654275743498377696443357490882741938938847926041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d0ddbb79fb587cc
  have hBridge3 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge10 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3895438337594814789654275743498377696443357490882741938938847926041 : Int) * (15734469733975112686281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E2AtanP3 * (q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E2AtanP3 * (q11EdgeS005G026082E2AtanDown ^ 2)) = q11EdgeS005G026082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2AtanDown ^ 2) 3 q11EdgeS005G026082E2AtanP3 q11EdgeS005G026082E2AtanP4 q11EdgeS005G026082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b614345a1b38b8fe : q11EdgeS005G026082E2AtanP5 = N3.frac (964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanP5_exact : (q11EdgeS005G026082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G026082E2AtanP5 = N3.frac (964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b614345a1b38b8fe
  have hBridge2 : q11EdgeS005G026082E2AtanP4 = N3.frac (61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c05108c3726886c
  have hBridge3 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge10 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61292656623451940667170036022187744186810471785337745592776511288243495492802185123343521 : Int) * (15734469733975112686281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E2AtanP4 * (q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E2AtanP4 * (q11EdgeS005G026082E2AtanDown ^ 2)) = q11EdgeS005G026082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2AtanDown ^ 2) 4 q11EdgeS005G026082E2AtanP4 q11EdgeS005G026082E2AtanP5 q11EdgeS005G026082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_53f3d126435e779c : q11EdgeS005G026082E2AtanP6 = N3.frac (15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanP6_exact : (q11EdgeS005G026082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G026082E2AtanP6 = N3.frac (15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_53f3d126435e779c
  have hBridge2 : q11EdgeS005G026082E2AtanP5 = N3.frac (964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b614345a1b38b8fe
  have hBridge3 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125437114659 : Int) * (125437114659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15734469733975112686281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E2AtanDown ^ 2) = (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanDown) := pow_two q11EdgeS005G026082E2AtanDown
  have hBridge10 : (q11EdgeS005G026082E2AtanDown ^ 2) = N3.frac (15734469733975112686281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (964407450556633785457091907522699578522703093066363632244017807392036991197176535963523157571920049082666935401 : Int) * (15734469733975112686281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E2AtanP5 * (q11EdgeS005G026082E2AtanDown ^ 2)) = N3.frac (15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E2AtanP5 * (q11EdgeS005G026082E2AtanDown ^ 2)) = q11EdgeS005G026082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E2AtanDown ^ 2) 5 q11EdgeS005G026082E2AtanP5 q11EdgeS005G026082E2AtanP6 q11EdgeS005G026082E2AtanP5_exact hBridge19
def q11EdgeS005G026082E2AtanSeries : QI := ⟨((1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189 : Rat) / (5005 * 2 ^ 520)), ((1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G026082E2AtanShifted : QI := ⟨((587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G026082E2AtanPositive : QI := ⟨((1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653 : Rat) / (477313995361328125 * 2 ^ 520)), ((1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G026082E2AtanValue : QI := ⟨((-83303425665 : Rat) / 68719476736), ((-666427405319 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fa0567f1dce8f457 : q11EdgeS005G026082E2AtanSeries.lo = N3.frac (1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_727835fa009de904 : q11EdgeS005G026082E2AtanSeries.hi = N3.frac (1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanSeries_exact : atser q11EdgeS005G026082E2AtanRatio = q11EdgeS005G026082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082E2AtanRatio q11EdgeS005G026082E2AtanDown q11EdgeS005G026082E2AtanUp q11EdgeS005G026082E2AtanH0 q11EdgeS005G026082E2AtanP6 q11EdgeS005G026082E2AtanSeries
    q11EdgeS005G026082E2AtanDown_exact q11EdgeS005G026082E2AtanUp_exact q11EdgeS005G026082E2AtanH0_exact q11EdgeS005G026082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E2AtanDown = N3.frac (125437114659) (1099511627776) := by simp only [q11EdgeS005G026082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082E2AtanUp = N3.frac (31359278665) (274877906944) := by simp only [q11EdgeS005G026082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082E2AtanH0 = N3.frac (989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_032bfb1cb9a8d321
  have hBridge7 : q11EdgeS005G026082E2AtanP6 = N3.frac (15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_53f3d126435e779c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (125437114659 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (125437114659 : Int) * (989886468100923498236813035369972669924318931735341237566854118035049462436870753782203602167739052964832268185668813014437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (124168502398568086832118501052449084282993154692570392659164438181888819200430070291342031158797504537541739119108776798692365391331983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanH0) = N3.frac (124168502398568086832118501052449084282993154692570392659164438181888819200430070291342031158797504537541739119108776798692365391331983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (125437114659 : Int) * (15174439842003454239421518048376978250124094689196400238540770447564858295466810489550640676985939053796003514502861443147487005933681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1903437950347485133704376597266100929616765246507301825291893573477391877347557607306787635985994619621795262044662400227681537411015756946929779 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanP6) = N3.frac (1903437950347485133704376597266100929616765246507301825291893573477391877347557607306787635985994619621795262044662400227681537411015756946929779) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1903437950347485133704376597266100929616765246507301825291893573477391877347557607306787635985994619621795262044662400227681537411015756946929779 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1903437950347485133704376597266100929616765246507301825291893573477391877347557607306787635985994619621795262044662400227681537411015756946929779 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanP6) / (13 : Rat)) = N3.frac (1903437950347485133704376597266100929616765246507301825291893573477391877347557607306787635985994619621795262044662400227681537411015756946929779) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((124168502398568086832118501052449084282993154692570392659164438181888819200430070291342031158797504537541739119108776798692365391331983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1903437950347485133704376597266100929616765246507301825291893573477391877347557607306787635985994619621795262044662400227681537411015756946929779 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanH0) - ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanP6) / (13 : Rat))) = N3.frac (1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((124168502398568086832118501052449084282993154692570392659164438181888819200430070291342031158797504537541739119108776798692365391331983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1903437950347485133704376597266100929616765246507301825291893573477391877347557607306787635985994619621795262044662400227681537411015756946929779 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1951436610923362472019588047293527357597634641201971814674805341910830324463510227335105360202820576855250231830794035919560025934393568038362504884021421516019 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanH0) + ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanP6) / (13 : Rat))) = N3.frac (1951436610923362472019588047293527357597634641201971814674805341910830324463510227335105360202820576855250231830794035919560025934393568038362504884021421516019) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((31359278665 : Int) * 1099511627776 - (125437114659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082E2AtanUp - q11EdgeS005G026082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1951436610923362472019588047293527357597634641201971814674805341910830324463510227335105360202820576855250231830794035919560025934393568038362504884021421516019 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanH0) + ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G026082E2AtanUp - q11EdgeS005G026082E2AtanDown)) = N3.frac (1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082E2AtanSeries.lo = N3.frac (1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa0567f1dce8f457
  have hBridge52 : q11EdgeS005G026082E2AtanSeries.hi = N3.frac (1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_727835fa009de904
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanH0) - ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanP6) / (13 : Rat))) = q11EdgeS005G026082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanH0) + ((q11EdgeS005G026082E2AtanDown * q11EdgeS005G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G026082E2AtanUp - q11EdgeS005G026082E2AtanDown)) = q11EdgeS005G026082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d90b795bc9f0488 : q11EdgeS005G026082E2AtanShifted.lo = N3.frac (587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7853fb4c88da312e : q11EdgeS005G026082E2AtanShifted.hi = N3.frac (587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanShifted_exact : atanS q11EdgeS005G026082E2AtanReduced = q11EdgeS005G026082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082E2AtanReduced q11EdgeS005G026082E2AtanRatio q11EdgeS005G026082E2AtanIndex q11EdgeS005G026082E2AtanSeries q11EdgeS005G026082E2AtanShifted
    q11EdgeS005G026082E2AtanIndex_exact q11EdgeS005G026082E2AtanRatio_exact q11EdgeS005G026082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082E2AtanSeries.lo = N3.frac (1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa0567f1dce8f457
  have hBridge9 : q11EdgeS005G026082E2AtanSeries.hi = N3.frac (1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_727835fa009de904
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1951436610921896824797820483740574987617739743486166905434994719505355566411932635589547740845194350375541015973685253567785635886218253254556022751172285586189 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G026082E2AtanSeries.lo) = N3.frac (587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1951436610938986823513919588411592251732749438562243548378843522520880405046435212887898287131522708901083009146448969709822666081985285156637342751979403846899 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G026082E2AtanSeries.hi) = N3.frac (587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082E2AtanShifted.lo = N3.frac (587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d90b795bc9f0488
  have hBridge21 : q11EdgeS005G026082E2AtanShifted.hi = N3.frac (587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7853fb4c88da312e
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G026082E2AtanSeries.lo) = q11EdgeS005G026082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G026082E2AtanSeries.hi) = q11EdgeS005G026082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eabdac419604d624 : q11EdgeS005G026082E2AtanPositive.lo = N3.frac (1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47a1e74208a508a8 : q11EdgeS005G026082E2AtanPositive.hi = N3.frac (1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E2AtanPositive_exact : atanP q11EdgeS005G026082E2AtanMagnitude = q11EdgeS005G026082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082E2AtanMagnitude q11EdgeS005G026082E2AtanReduced q11EdgeS005G026082E2AtanShifted q11EdgeS005G026082E2AtanPositive
    q11EdgeS005G026082E2AtanReduced_exact q11EdgeS005G026082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E2AtanMagnitude = N3.frac (22201884166187453210911) (8320674243725000000000) := by simp only [q11EdgeS005G026082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8320674243725000000000 < (22201884166187453210911 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082E2AtanShifted.lo = N3.frac (587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d90b795bc9f0488
  have hBridge24 : q11EdgeS005G026082E2AtanShifted.hi = N3.frac (587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7853fb4c88da312e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (587459880529458969451629707200796598727800460611982370459501359499205116539594033887951521938745247466355810698402349310521228970072330623204438292320673818612714754830611587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082E2AtanShifted.hi) = N3.frac (1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (587459880527829140164057092820916555150749859742281078803361763829197212276238600718436466290014623547210664884052765094432133069128441615964417964681504119612171826936302461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082E2AtanShifted.lo) = N3.frac (1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082E2AtanPositive.lo = N3.frac (1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eabdac419604d624
  have hBridge46 : q11EdgeS005G026082E2AtanPositive.hi = N3.frac (1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47a1e74208a508a8
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082E2AtanShifted.hi) = q11EdgeS005G026082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082E2AtanShifted.lo) = q11EdgeS005G026082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082E2AtanValue_exact : atanI q11EdgeS005G026082E2AtanArgument = q11EdgeS005G026082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082E2AtanArgument q11EdgeS005G026082E2AtanMagnitude q11EdgeS005G026082E2AtanPositive q11EdgeS005G026082E2AtanValue
    q11EdgeS005G026082E2AtanMagnitude_exact q11EdgeS005G026082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E2AtanArgument = N3.frac (-22201884166187453210911) (8320674243725000000000) := by simp only [q11EdgeS005G026082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-22201884166187453210911 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082E2AtanPositive.lo = N3.frac (1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eabdac419604d624
  have hBridge10 : q11EdgeS005G026082E2AtanPositive.hi = N3.frac (1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47a1e74208a508a8
  have hBridge11 : (-q11EdgeS005G026082E2AtanPositive.hi) = N3.frac (-1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1332854810640 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1398943763641894989627424370234977678290639121714799323728239114414950989158809753875198254204353617941243832825879305636011678501477260648811233144253879420742541284061741056 rfl
  have hInt14 : (-1986026005967781629841131081382610035093339571244244050062591752521316352268854630664513658279920002469348810299532042771085651464537676951414345106337345648002107228039001219 : Int) * 1099511627776 < ((-1332854810640 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 239388235610124016314177073027235697393790222329754603408148215317163975941729860843878427004761412712774952579964509904101558399738378574379694914228808579257458715938258943 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082E2AtanPositive.hi)) = N3.frac (-1332854810640) 1099511627776 := root129_rdn_cert (-1332854810640 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082E2AtanPositive.lo) = N3.frac (-1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1332854810638 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1552628026372665044983153622380182234357693926859152726849161043538851192294250752535472262853317925611598983575095915875191930827271969642592211988349153769671422537233334271 rfl
  have hInt19 : (-1986026005966151800545366807006469896486580963158231691528030010131085678369817260846338027805686680476608281079136883401726461636564568866473758594192097752885609659852278653 : Int) * 1099511627776 ≤ (-1332854810638 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85703972879353960958447820882031141326735417185401200287226286193263772806288862183604418355797105042419801830747899664921306073943669580598716070133534230328577462766665728 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082E2AtanPositive.lo)) = N3.frac (-1332854810638) 1099511627776 := root129_rup_cert (-1332854810638 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082E2AtanValue.lo = N3.frac (-83303425665) (68719476736) := by simp only [q11EdgeS005G026082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082E2AtanValue.hi = N3.frac (-666427405319) (549755813888) := by simp only [q11EdgeS005G026082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1332854810640 : Int) * 68719476736 = (-83303425665 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082E2AtanPositive.hi)) = q11EdgeS005G026082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1332854810638 : Int) * 549755813888 = (-666427405319 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082E2AtanPositive.lo)) = q11EdgeS005G026082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082E2 : EV := ⟨⟨((-156143617171 : Rat) / 549755813888), ((-156143617169 : Rat) / 549755813888)⟩, ⟨((1532269880491 : Rat) / 2199023255552), ((1532269880493 : Rat) / 2199023255552)⟩, ⟨((-83303425665 : Rat) / 68719476736), ((-666427405319 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G026082E2AtU_exact : edge q11EdgeS005G026082E2U q11EdgeS005G026082Y = q11EdgeS005G026082E2 := by
  refine q11Edge082_exact q11EdgeS005G026082E2U q11EdgeS005G026082Y q11EdgeS005G026082E2LogArgument q11EdgeS005G026082E2AtanArgument q11EdgeS005G026082E2LogValue q11EdgeS005G026082E2AtanValue q11EdgeS005G026082E2
    q11EdgeS005G026082E2LogArgument_exact q11EdgeS005G026082E2AtanArgument_exact q11EdgeS005G026082E2LogValue_exact q11EdgeS005G026082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E2U = N3.frac (-22201884166187453210911) (11811754332707400805000) := by simp only [q11EdgeS005G026082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (11811754332707400805000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-22201884166187453210911 : Int) * 1 < (0 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082E2LogValue.lo = N3.frac (1532269880491) (1099511627776) := by simp only [q11EdgeS005G026082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082E2LogValue.hi = N3.frac (1532269880493) (1099511627776) := by simp only [q11EdgeS005G026082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1532269880491 : Int) * (2199023255552 : Int) = (1532269880491 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.lo) = N3.frac (1532269880491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1532269880493 : Int) * (2199023255552 : Int) = (1532269880493 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.hi) = N3.frac (1532269880493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082E2AtanValue.lo = N3.frac (-83303425665) (68719476736) := by simp only [q11EdgeS005G026082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082E2AtanValue.hi = N3.frac (-666427405319) (549755813888) := by simp only [q11EdgeS005G026082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1532269880493 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-666753375059 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.hi) - (1 : Rat)) = N3.frac (-666753375059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-22201884166187453210911 : Int) * (-666753375059 : Int) * (25974322466490669872455205519360000 : Int) = (14803181200474456476834555814068749 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.hi) - (1 : Rat))) = N3.frac (14803181200474456476834555814068749) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2536554928368229479731953664 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-83303425665 : Int) * (2536554928368229479731953664 : Int) = (-2166064588577580094381640625 : Int) * 2362350866541480161 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082E2AtanValue.lo) = N3.frac (-2166064588577580094381640625) (2536554928368229479731953664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2536554928368229479731953664 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((14803181200474456476834555814068749 : Int) * 2536554928368229479731953664 + (-2166064588577580094381640625 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (-7377320186559963689633444185931251 : Int) * 25974322466490669872455205519360000 * 2536554928368229479731953664 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E2AtanValue.lo)) = N3.frac (-7377320186559963689633444185931251) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1532269880491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-666753375061 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.lo) - (1 : Rat)) = N3.frac (-666753375061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-22201884166187453210911 : Int) * (-666753375061 : Int) * (25974322466490669872455205519360000 : Int) = (14803181200518860245166930720490571 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.lo) - (1 : Rat))) = N3.frac (14803181200518860245166930720490571) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-666427405319 : Int) * (20292439426945835837855629312 : Int) = (-17328516708594638648041484375 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082E2AtanValue.hi) = N3.frac (-17328516708594638648041484375) (20292439426945835837855629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((14803181200518860245166930720490571 : Int) * 20292439426945835837855629312 + (-17328516708594638648041484375 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (-7377320186482277224326169279509429 : Int) * 25974322466490669872455205519360000 * 20292439426945835837855629312 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E2AtanValue.hi)) = N3.frac (-7377320186482277224326169279509429) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (-312287234342 : Int) * 25974322466490669872455205519360000 ≤ (-7377320186559963689633444185931251 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-7377320186559963689633444185931251 : Int) * 1099511627776 < ((-312287234342 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E2AtanValue.lo))) = N3.frac (-312287234342) 1099511627776 := root129_rdn_cert (-312287234342 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt83 : ((-312287234338 : Int)-1) * 25974322466490669872455205519360000 < (-7377320186482277224326169279509429 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-7377320186482277224326169279509429 : Int) * 1099511627776 ≤ (-312287234338 : Int) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E2AtanValue.hi))) = N3.frac (-312287234338) 1099511627776 := root129_rup_cert (-312287234338 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082E2.g.lo = N3.frac (-156143617171) (549755813888) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-312287234342 : Int) * 549755813888 = (-156143617171 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E2AtanValue.lo))) = q11EdgeS005G026082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082E2.g.hi = N3.frac (-156143617169) (549755813888) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-312287234338 : Int) * 549755813888 = (-156143617169 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E2AtanValue.hi))) = q11EdgeS005G026082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082E2.l.lo = N3.frac (1532269880491) (2199023255552) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1532269880491 : Int) * 2199023255552 = (1532269880491 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.lo) = q11EdgeS005G026082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082E2.l.hi = N3.frac (1532269880493) (2199023255552) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1532269880493 : Int) * 2199023255552 = (1532269880493 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E2LogValue.hi) = q11EdgeS005G026082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082E2.a.lo = N3.frac (-83303425665) (68719476736) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-83303425665 : Int) * 68719476736 = (-83303425665 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082E2AtanValue.lo = q11EdgeS005G026082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082E2.a.hi = N3.frac (-666427405319) (549755813888) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-666427405319 : Int) * 549755813888 = (-666427405319 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082E2AtanValue.hi = q11EdgeS005G026082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082E2_exact : edge (q11EdgeS005G026082X - 2) q11EdgeS005G026082Y = q11EdgeS005G026082E2 := by
  rw [q11EdgeS005G026082E2U_exact]
  exact q11EdgeS005G026082E2AtU_exact

end Li2Lean.P0.Q11Data
end
