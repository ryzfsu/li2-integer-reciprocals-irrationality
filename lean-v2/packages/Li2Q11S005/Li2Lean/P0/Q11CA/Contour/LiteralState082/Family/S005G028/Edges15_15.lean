/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G028.Coordinates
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

def q11EdgeS005G028082E2U : Rat := ((-31452161881164754784911 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082E2LogArgument : Rat := ((1086672612267000926340532985494333069873277921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082E2AtanArgument : Rat := ((-31452161881164754784911 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082E2U_exact : q11EdgeS005G028082X - 2 = q11EdgeS005G028082E2U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 1 - (2 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (-31452161881164754784911 : Int) * 16113808892737770805000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - (2 : Rat)) = N3.frac (-31452161881164754784911) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082E2U = N3.frac (-31452161881164754784911) (16113808892737770805000) := by simp only [q11EdgeS005G028082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-31452161881164754784911 : Int) * 16113808892737770805000 = (-31452161881164754784911 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - (2 : Rat)) = q11EdgeS005G028082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082E2LogArgument_exact : q11EdgeS005G028082E2U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082E2LogArgument := by
  have hBridge1 : q11EdgeS005G028082E2U = N3.frac (-31452161881164754784911) (16113808892737770805000) := by simp only [q11EdgeS005G028082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-31452161881164754784911 : Int) * (-31452161881164754784911 : Int) * (259654837031674863180278301880710348025000000 : Int) = (989238486998993246492407360494333069873277921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E2U * q11EdgeS005G028082E2U) = N3.frac (989238486998993246492407360494333069873277921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2U ^ 2) = (q11EdgeS005G028082E2U * q11EdgeS005G028082E2U) := pow_two q11EdgeS005G028082E2U
  have hBridge8 : (q11EdgeS005G028082E2U ^ 2) = N3.frac (989238486998993246492407360494333069873277921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1974174513745000000 : Int) * (1974174513745000000 : Int) * (10386193481266994527211132075228413921 : Int) = (3897365010720307193925025000000000000 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G028082Y * q11EdgeS005G028082Y) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G028082Y ^ 2) = (q11EdgeS005G028082Y * q11EdgeS005G028082Y) := pow_two q11EdgeS005G028082Y
  have hBridge16 : (q11EdgeS005G028082Y ^ 2) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := hBridge15.trans hBridge14
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((989238486998993246492407360494333069873277921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (1086672612267000926340532985494333069873277921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082E2U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (1086672612267000926340532985494333069873277921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082E2LogArgument = N3.frac (1086672612267000926340532985494333069873277921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1086672612267000926340532985494333069873277921 : Int) * 259654837031674863180278301880710348025000000 = (1086672612267000926340532985494333069873277921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082E2U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082E2AtanArgument_exact : q11EdgeS005G028082E2U / q11EdgeS005G028082Y = q11EdgeS005G028082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G028082E2U = N3.frac (-31452161881164754784911) (16113808892737770805000) := by simp only [q11EdgeS005G028082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-31452161881164754784911 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (-31452161881164754784911 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E2U / q11EdgeS005G028082Y) = N3.frac (-31452161881164754784911) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082E2AtanArgument = N3.frac (-31452161881164754784911) (9870872568725000000000) := by simp only [q11EdgeS005G028082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-31452161881164754784911 : Int) * 9870872568725000000000 = (-31452161881164754784911 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082E2U / q11EdgeS005G028082Y) = q11EdgeS005G028082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082E2LogK : Int := 2
def q11EdgeS005G028082E2LogDown : Rat := ((1150382163521 : Rat) / 1099511627776)
def q11EdgeS005G028082E2LogUp : Rat := ((575191081761 : Rat) / 549755813888)
def q11EdgeS005G028082E2LogY : Rat := ((50870535745 : Rat) / 2249893791297)
theorem q11EdgeS005G028082E2LogK_exact : logRed q11EdgeS005G028082E2LogArgument = q11EdgeS005G028082E2LogK := by
  have hBridge1 : q11EdgeS005G028082E2LogArgument = N3.frac (1086672612267000926340532985494333069873277921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-32070113583779110305872157052504273928079519 : Int) * 1086672612267000926340532985494333069873277921 + (134215539761092214135158014368279443155323875 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082E2LogArgument.num = (1086672612267000926340532985494333069873277921 : Int) ∧ q11EdgeS005G028082E2LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (-32070113583779110305872157052504273928079519) (134215539761092214135158014368279443155323875) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1086672612267000926340532985494333069873277921 := by decide +kernel
  have hInt6 : (1086672612267000926340532985494333069873277921 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1086672612267000926340532985494333069873277921 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1038619348126699452721113207522841392100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1086672612267000926340532985494333069873277921 : Int) * 1 * (1038619348126699452721113207522841392100000000 : Int) = (1086672612267000926340532985494333069873277921 : Int) * 259654837031674863180278301880710348025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082E2LogArgument / pow2z (2 : Int)) = N3.frac (1086672612267000926340532985494333069873277921) (1038619348126699452721113207522841392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1038619348126699452721113207522841392100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1086672612267000926340532985494333069873277921 : Int) * 3 ≤ (4 : Int) * 1038619348126699452721113207522841392100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1038619348126699452721113207522841392100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1038619348126699452721113207522841392100000000 ≤ (1086672612267000926340532985494333069873277921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 147 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1086672612267000926340532985494333069873277921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G028082E2LogDown_exact : rdn (q11EdgeS005G028082E2LogArgument / pow2z q11EdgeS005G028082E2LogK) = q11EdgeS005G028082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G028082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G028082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogArgument = N3.frac (1086672612267000926340532985494333069873277921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1038619348126699452721113207522841392100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1086672612267000926340532985494333069873277921 : Int) * 1 * (1038619348126699452721113207522841392100000000 : Int) = (1086672612267000926340532985494333069873277921 : Int) * 259654837031674863180278301880710348025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E2LogArgument / pow2z q11EdgeS005G028082E2LogK) = N3.frac (1086672612267000926340532985494333069873277921) (1038619348126699452721113207522841392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1038619348126699452721113207522841392100000000 : Nat) := by decide +kernel
  have hInt17 : (1150382163521 : Int) * 1038619348126699452721113207522841392100000000 ≤ (1086672612267000926340532985494333069873277921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1086672612267000926340532985494333069873277921 : Int) * 1099511627776 < ((1150382163521 : Int)+1) * 1038619348126699452721113207522841392100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082E2LogArgument / pow2z q11EdgeS005G028082E2LogK)) = N3.frac (1150382163521) 1099511627776 := root129_rdn_cert (1150382163521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082E2LogDown = N3.frac (1150382163521) (1099511627776) := by simp only [q11EdgeS005G028082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1150382163521 : Int) * 1099511627776 = (1150382163521 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082E2LogArgument / pow2z q11EdgeS005G028082E2LogK)) = q11EdgeS005G028082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082E2LogUp_exact : rup (q11EdgeS005G028082E2LogArgument / pow2z q11EdgeS005G028082E2LogK) = q11EdgeS005G028082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G028082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G028082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogArgument = N3.frac (1086672612267000926340532985494333069873277921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1038619348126699452721113207522841392100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1086672612267000926340532985494333069873277921 : Int) * 1 * (1038619348126699452721113207522841392100000000 : Int) = (1086672612267000926340532985494333069873277921 : Int) * 259654837031674863180278301880710348025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E2LogArgument / pow2z q11EdgeS005G028082E2LogK) = N3.frac (1086672612267000926340532985494333069873277921) (1038619348126699452721113207522841392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1038619348126699452721113207522841392100000000 : Nat) := by decide +kernel
  have hInt17 : ((1150382163522 : Int)-1) * 1038619348126699452721113207522841392100000000 < (1086672612267000926340532985494333069873277921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1086672612267000926340532985494333069873277921 : Int) * 1099511627776 ≤ (1150382163522 : Int) * 1038619348126699452721113207522841392100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082E2LogArgument / pow2z q11EdgeS005G028082E2LogK)) = N3.frac (1150382163522) 1099511627776 := root129_rup_cert (1150382163522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082E2LogUp = N3.frac (575191081761) (549755813888) := by simp only [q11EdgeS005G028082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1150382163522 : Int) * 549755813888 = (575191081761 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082E2LogArgument / pow2z q11EdgeS005G028082E2LogK)) = q11EdgeS005G028082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082E2LogY_exact : logCoordinate q11EdgeS005G028082E2LogDown = q11EdgeS005G028082E2LogY := by
  have hBridge1 : q11EdgeS005G028082E2LogDown = N3.frac (1150382163521) (1099511627776) := by simp only [q11EdgeS005G028082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1150382163521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (50870535745 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082E2LogDown - (1 : Rat)) = N3.frac (50870535745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1150382163521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2249893791297 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082E2LogDown + (1 : Rat)) = N3.frac (2249893791297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50870535745 : Int) * 1099511627776 * (2249893791297 : Int) = (50870535745 : Int) * 1099511627776 * (2249893791297 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082E2LogDown - (1 : Rat)) / (q11EdgeS005G028082E2LogDown + (1 : Rat))) = N3.frac (50870535745) (2249893791297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082E2LogDown = ((q11EdgeS005G028082E2LogDown - (1 : Rat)) / (q11EdgeS005G028082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082E2LogDown = N3.frac (50870535745) (2249893791297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50870535745 : Int) * 2249893791297 = (50870535745 : Int) * 2249893791297 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082E2LogDown = q11EdgeS005G028082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082E2LogH0 : Rat := ((255967555453302039664951249964615480191319395864867621668458671751844210436908346294391084336150284742290038046993925202414748 : Rat) / 255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773)
def q11EdgeS005G028082E2LogH1 : Rat := ((16857720496950675042994083444645502948875403362450592452666752254598234099376863907195810961978844239 : Rat) / 50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597)
def q11EdgeS005G028082E2LogH2 : Rat := ((9991287333779810938466238194578896774792404059365920234434616734711448794208 : Rat) / 49938194095339674384545263353587046081688422963398807352003066989862219601665)
def q11EdgeS005G028082E2LogH3 : Rat := ((281976862922111279941576500888680163011485715252791 : Rat) / 1973053194312011046194668195588294808218235462575437)
def q11EdgeS005G028082E2LogH4 : Rat := ((6189503677327502714078836 : Rat) / 55682242793284674522364299)
def q11EdgeS005G028082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082E2LogP1 : Rat := ((2587811406983322705025 : Rat) / 5062022072116788592942209)
def q11EdgeS005G028082E2LogP2 : Rat := ((6696767878113004260651860572517683160250625 : Rat) / 25624067458597546054476210332315516989847213799681)
def q11EdgeS005G028082E2LogP3 : Rat := ((17329972304900334087472090626896488326757926573412285131946890625 : Rat) / 129709595052830323076740943775550769043346553151685213901306667506135635329)
def q11EdgeS005G028082E2LogP4 : Rat := ((44846700013326149489633808408867693992761820309727748251504476006122074284012812890625 : Rat) / 656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761)
def q11EdgeS005G028082E2LogP5 : Rat := ((116054801860044540015884021027400769740687092093132415597444312400667625032782807193822674752118564462890625 : Rat) / 3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049)
def q11EdgeS005G028082E2LogP6 : Rat := ((300327940088612598017287489343252482491467423741760078550518952211066364821392113040051564738103385788848621262638195605712890625 : Rat) / 16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241)
theorem q11EdgeS005G028082E2LogH6_exact : hsum (q11EdgeS005G028082E2LogY ^ 2) 6 0 = q11EdgeS005G028082E2LogH6 := by
  have hBridge1 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge8 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082E2LogH5_exact : hsum (q11EdgeS005G028082E2LogY ^ 2) 5 1 = q11EdgeS005G028082E2LogH5 := by
  have hBridge1 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge8 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2587811406983322705025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5062022072116788592942209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH6)) = q11EdgeS005G028082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 5 0 q11EdgeS005G028082E2LogH6 q11EdgeS005G028082E2LogH5 q11EdgeS005G028082E2LogH6_exact hBridge32
theorem q11EdgeS005G028082E2LogH4_exact : hsum (q11EdgeS005G028082E2LogY ^ 2) 4 2 = q11EdgeS005G028082E2LogH4 := by
  have hBridge1 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge8 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogH4 = N3.frac (6189503677327502714078836) (55682242793284674522364299) := by simp only [q11EdgeS005G028082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55682242793284674522364299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2587811406983322705025 : Int) * (1 : Int) * (55682242793284674522364299 : Int) = (2587811406983322705025 : Int) * 5062022072116788592942209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH5) = N3.frac (2587811406983322705025) (55682242793284674522364299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55682242793284674522364299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55682242793284674522364299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55682242793284674522364299 + (2587811406983322705025 : Int) * 9) * (55682242793284674522364299 : Int) = (6189503677327502714078836 : Int) * 9 * 55682242793284674522364299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH5)) = N3.frac (6189503677327502714078836) (55682242793284674522364299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55682242793284674522364299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55682242793284674522364299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6189503677327502714078836 : Int) * 55682242793284674522364299 = (6189503677327502714078836 : Int) * 55682242793284674522364299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH5)) = q11EdgeS005G028082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 4 1 q11EdgeS005G028082E2LogH5 q11EdgeS005G028082E2LogH4 q11EdgeS005G028082E2LogH5_exact hBridge32
theorem q11EdgeS005G028082E2LogH3_exact : hsum (q11EdgeS005G028082E2LogY ^ 2) 3 3 = q11EdgeS005G028082E2LogH3 := by
  have hBridge1 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge8 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogH3 = N3.frac (281976862922111279941576500888680163011485715252791) (1973053194312011046194668195588294808218235462575437) := by simp only [q11EdgeS005G028082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E2LogH4 = N3.frac (6189503677327502714078836) (55682242793284674522364299) := by simp only [q11EdgeS005G028082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55682242793284674522364299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (281864742044573006599238313655470686888319351796491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2587811406983322705025 : Int) * (6189503677327502714078836 : Int) * (281864742044573006599238313655470686888319351796491 : Int) = (16017268219753334619741033315639446166623350900 : Int) * 5062022072116788592942209 * 55682242793284674522364299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH4) = N3.frac (16017268219753334619741033315639446166623350900) (281864742044573006599238313655470686888319351796491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (281864742044573006599238313655470686888319351796491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1973053194312011046194668195588294808218235462575437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 281864742044573006599238313655470686888319351796491 + (16017268219753334619741033315639446166623350900 : Int) * 7) * (1973053194312011046194668195588294808218235462575437 : Int) = (281976862922111279941576500888680163011485715252791 : Int) * 7 * 281864742044573006599238313655470686888319351796491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH4)) = N3.frac (281976862922111279941576500888680163011485715252791) (1973053194312011046194668195588294808218235462575437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1973053194312011046194668195588294808218235462575437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1973053194312011046194668195588294808218235462575437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (281976862922111279941576500888680163011485715252791 : Int) * 1973053194312011046194668195588294808218235462575437 = (281976862922111279941576500888680163011485715252791 : Int) * 1973053194312011046194668195588294808218235462575437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH4)) = q11EdgeS005G028082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 3 2 q11EdgeS005G028082E2LogH4 q11EdgeS005G028082E2LogH3 q11EdgeS005G028082E2LogH4_exact hBridge32
theorem q11EdgeS005G028082E2LogH2_exact : hsum (q11EdgeS005G028082E2LogY ^ 2) 2 4 = q11EdgeS005G028082E2LogH2 := by
  have hBridge1 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge8 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogH2 = N3.frac (9991287333779810938466238194578896774792404059365920234434616734711448794208) (49938194095339674384545263353587046081688422963398807352003066989862219601665) := by simp only [q11EdgeS005G028082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E2LogH3 = N3.frac (281976862922111279941576500888680163011485715252791) (1973053194312011046194668195588294808218235462575437) := by simp only [q11EdgeS005G028082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1973053194312011046194668195588294808218235462575437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9987638819067934876909052670717409216337684592679761470400613397972443920333 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2587811406983322705025 : Int) * (281976862922111279941576500888680163011485715252791 : Int) * (9987638819067934876909052670717409216337684592679761470400613397972443920333 : Int) = (729702942375212311437104772297511690943893337231752806800667347800974775 : Int) * 5062022072116788592942209 * 1973053194312011046194668195588294808218235462575437 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH3) = N3.frac (729702942375212311437104772297511690943893337231752806800667347800974775) (9987638819067934876909052670717409216337684592679761470400613397972443920333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9987638819067934876909052670717409216337684592679761470400613397972443920333 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49938194095339674384545263353587046081688422963398807352003066989862219601665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9987638819067934876909052670717409216337684592679761470400613397972443920333 + (729702942375212311437104772297511690943893337231752806800667347800974775 : Int) * 5) * (49938194095339674384545263353587046081688422963398807352003066989862219601665 : Int) = (9991287333779810938466238194578896774792404059365920234434616734711448794208 : Int) * 5 * 9987638819067934876909052670717409216337684592679761470400613397972443920333 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH3)) = N3.frac (9991287333779810938466238194578896774792404059365920234434616734711448794208) (49938194095339674384545263353587046081688422963398807352003066989862219601665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49938194095339674384545263353587046081688422963398807352003066989862219601665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49938194095339674384545263353587046081688422963398807352003066989862219601665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9991287333779810938466238194578896774792404059365920234434616734711448794208 : Int) * 49938194095339674384545263353587046081688422963398807352003066989862219601665 = (9991287333779810938466238194578896774792404059365920234434616734711448794208 : Int) * 49938194095339674384545263353587046081688422963398807352003066989862219601665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH3)) = q11EdgeS005G028082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 2 3 q11EdgeS005G028082E2LogH3 q11EdgeS005G028082E2LogH2 q11EdgeS005G028082E2LogH3_exact hBridge32
theorem q11EdgeS005G028082E2LogH1_exact : hsum (q11EdgeS005G028082E2LogY ^ 2) 1 5 = q11EdgeS005G028082E2LogH1 := by
  have hBridge1 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge8 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogH1 = N3.frac (16857720496950675042994083444645502948875403362450592452666752254598234099376863907195810961978844239) (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597) := by simp only [q11EdgeS005G028082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E2LogH2 = N3.frac (9991287333779810938466238194578896774792404059365920234434616734711448794208) (49938194095339674384545263353587046081688422963398807352003066989862219601665) := by simp only [q11EdgeS005G028082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49938194095339674384545263353587046081688422963398807352003066989862219601665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2587811406983322705025 : Int) * (9991287333779810938466238194578896774792404059365920234434616734711448794208 : Int) * (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 : Int) = (5171113466560676705364175819117964321366737914871388900566916503709478557502400755521077022499040 : Int) * 5062022072116788592942209 * 49938194095339674384545263353587046081688422963398807352003066989862219601665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH2) = N3.frac (5171113466560676705364175819117964321366737914871388900566916503709478557502400755521077022499040) (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 + (5171113466560676705364175819117964321366737914871388900566916503709478557502400755521077022499040 : Int) * 3) * (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 : Int) = (16857720496950675042994083444645502948875403362450592452666752254598234099376863907195810961978844239 : Int) * 3 * 50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH2)) = N3.frac (16857720496950675042994083444645502948875403362450592452666752254598234099376863907195810961978844239) (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16857720496950675042994083444645502948875403362450592452666752254598234099376863907195810961978844239 : Int) * 50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 = (16857720496950675042994083444645502948875403362450592452666752254598234099376863907195810961978844239 : Int) * 50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH2)) = q11EdgeS005G028082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 1 4 q11EdgeS005G028082E2LogH2 q11EdgeS005G028082E2LogH1 q11EdgeS005G028082E2LogH2_exact hBridge32
theorem q11EdgeS005G028082E2LogH0_exact : hsum (q11EdgeS005G028082E2LogY ^ 2) 0 6 = q11EdgeS005G028082E2LogH0 := by
  have hBridge1 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge8 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E2LogH0 = N3.frac (255967555453302039664951249964615480191319395864867621668458671751844210436908346294391084336150284742290038046993925202414748) (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773) := by simp only [q11EdgeS005G028082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E2LogH1 = N3.frac (16857720496950675042994083444645502948875403362450592452666752254598234099376863907195810961978844239) (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597) := by simp only [q11EdgeS005G028082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2587811406983322705025 : Int) * (16857720496950675042994083444645502948875403362450592452666752254598234099376863907195810961978844239 : Int) * (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 : Int) = (43624601397745524415276554575846102465565789506090171176521433684895646251698638960738497566953760849863174577916617600975 : Int) * 5062022072116788592942209 * 50557648150452343098866157806479154953662109873607163191298556014283573862458084519320869654869035597 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH1) = N3.frac (43624601397745524415276554575846102465565789506090171176521433684895646251698638960738497566953760849863174577916617600975) (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 + (43624601397745524415276554575846102465565789506090171176521433684895646251698638960738497566953760849863174577916617600975 : Int) * 1) * (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 : Int) = (255967555453302039664951249964615480191319395864867621668458671751844210436908346294391084336150284742290038046993925202414748 : Int) * 1 * 255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH1)) = N3.frac (255967555453302039664951249964615480191319395864867621668458671751844210436908346294391084336150284742290038046993925202414748) (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (255967555453302039664951249964615480191319395864867621668458671751844210436908346294391084336150284742290038046993925202414748 : Int) * 255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 = (255967555453302039664951249964615480191319395864867621668458671751844210436908346294391084336150284742290038046993925202414748 : Int) * 255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082E2LogY ^ 2) * q11EdgeS005G028082E2LogH1)) = q11EdgeS005G028082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 0 5 q11EdgeS005G028082E2LogH1 q11EdgeS005G028082E2LogH0 q11EdgeS005G028082E2LogH1_exact hBridge32
theorem q11EdgeS005G028082E2LogP0_exact : (q11EdgeS005G028082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082E2LogP0 := by
  have hBridge1 : q11EdgeS005G028082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082E2LogP1_exact : (q11EdgeS005G028082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082E2LogP1 := by
  have hBridge1 : q11EdgeS005G028082E2LogP1 = N3.frac (2587811406983322705025) (5062022072116788592942209) := by simp only [q11EdgeS005G028082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge10 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2587811406983322705025 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 1 * 5062022072116788592942209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E2LogP0 * (q11EdgeS005G028082E2LogY ^ 2)) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2587811406983322705025 : Int) * 5062022072116788592942209 = (2587811406983322705025 : Int) * 5062022072116788592942209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E2LogP0 * (q11EdgeS005G028082E2LogY ^ 2)) = q11EdgeS005G028082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 0 q11EdgeS005G028082E2LogP0 q11EdgeS005G028082E2LogP1 q11EdgeS005G028082E2LogP0_exact hBridge19
theorem q11EdgeS005G028082E2LogP2_exact : (q11EdgeS005G028082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082E2LogP2 := by
  have hBridge1 : q11EdgeS005G028082E2LogP2 = N3.frac (6696767878113004260651860572517683160250625) (25624067458597546054476210332315516989847213799681) := by simp only [q11EdgeS005G028082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E2LogP1 = N3.frac (2587811406983322705025) (5062022072116788592942209) := by simp only [q11EdgeS005G028082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge10 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge9.trans hBridge8
  have hInt11 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25624067458597546054476210332315516989847213799681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2587811406983322705025 : Int) * (2587811406983322705025 : Int) * (25624067458597546054476210332315516989847213799681 : Int) = (6696767878113004260651860572517683160250625 : Int) * 5062022072116788592942209 * 5062022072116788592942209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E2LogP1 * (q11EdgeS005G028082E2LogY ^ 2)) = N3.frac (6696767878113004260651860572517683160250625) (25624067458597546054476210332315516989847213799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25624067458597546054476210332315516989847213799681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25624067458597546054476210332315516989847213799681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6696767878113004260651860572517683160250625 : Int) * 25624067458597546054476210332315516989847213799681 = (6696767878113004260651860572517683160250625 : Int) * 25624067458597546054476210332315516989847213799681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E2LogP1 * (q11EdgeS005G028082E2LogY ^ 2)) = q11EdgeS005G028082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 1 q11EdgeS005G028082E2LogP1 q11EdgeS005G028082E2LogP2 q11EdgeS005G028082E2LogP1_exact hBridge19
theorem q11EdgeS005G028082E2LogP3_exact : (q11EdgeS005G028082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082E2LogP3 := by
  have hBridge1 : q11EdgeS005G028082E2LogP3 = N3.frac (17329972304900334087472090626896488326757926573412285131946890625) (129709595052830323076740943775550769043346553151685213901306667506135635329) := by simp only [q11EdgeS005G028082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E2LogP2 = N3.frac (6696767878113004260651860572517683160250625) (25624067458597546054476210332315516989847213799681) := by simp only [q11EdgeS005G028082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge10 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge9.trans hBridge8
  have hInt11 : (25624067458597546054476210332315516989847213799681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129709595052830323076740943775550769043346553151685213901306667506135635329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6696767878113004260651860572517683160250625 : Int) * (2587811406983322705025 : Int) * (129709595052830323076740943775550769043346553151685213901306667506135635329 : Int) = (17329972304900334087472090626896488326757926573412285131946890625 : Int) * 25624067458597546054476210332315516989847213799681 * 5062022072116788592942209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E2LogP2 * (q11EdgeS005G028082E2LogY ^ 2)) = N3.frac (17329972304900334087472090626896488326757926573412285131946890625) (129709595052830323076740943775550769043346553151685213901306667506135635329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129709595052830323076740943775550769043346553151685213901306667506135635329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (129709595052830323076740943775550769043346553151685213901306667506135635329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17329972304900334087472090626896488326757926573412285131946890625 : Int) * 129709595052830323076740943775550769043346553151685213901306667506135635329 = (17329972304900334087472090626896488326757926573412285131946890625 : Int) * 129709595052830323076740943775550769043346553151685213901306667506135635329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E2LogP2 * (q11EdgeS005G028082E2LogY ^ 2)) = q11EdgeS005G028082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 2 q11EdgeS005G028082E2LogP2 q11EdgeS005G028082E2LogP3 q11EdgeS005G028082E2LogP2_exact hBridge19
theorem q11EdgeS005G028082E2LogP4_exact : (q11EdgeS005G028082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082E2LogP4 := by
  have hBridge1 : q11EdgeS005G028082E2LogP4 = N3.frac (44846700013326149489633808408867693992761820309727748251504476006122074284012812890625) (656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761) := by simp only [q11EdgeS005G028082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E2LogP3 = N3.frac (17329972304900334087472090626896488326757926573412285131946890625) (129709595052830323076740943775550769043346553151685213901306667506135635329) := by simp only [q11EdgeS005G028082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge10 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge9.trans hBridge8
  have hInt11 : (129709595052830323076740943775550769043346553151685213901306667506135635329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17329972304900334087472090626896488326757926573412285131946890625 : Int) * (2587811406983322705025 : Int) * (656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761 : Int) = (44846700013326149489633808408867693992761820309727748251504476006122074284012812890625 : Int) * 129709595052830323076740943775550769043346553151685213901306667506135635329 * 5062022072116788592942209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E2LogP3 * (q11EdgeS005G028082E2LogY ^ 2)) = N3.frac (44846700013326149489633808408867693992761820309727748251504476006122074284012812890625) (656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44846700013326149489633808408867693992761820309727748251504476006122074284012812890625 : Int) * 656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761 = (44846700013326149489633808408867693992761820309727748251504476006122074284012812890625 : Int) * 656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E2LogP3 * (q11EdgeS005G028082E2LogY ^ 2)) = q11EdgeS005G028082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 3 q11EdgeS005G028082E2LogP3 q11EdgeS005G028082E2LogP4 q11EdgeS005G028082E2LogP3_exact hBridge19
theorem q11EdgeS005G028082E2LogP5_exact : (q11EdgeS005G028082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082E2LogP5 := by
  have hBridge1 : q11EdgeS005G028082E2LogP5 = N3.frac (116054801860044540015884021027400769740687092093132415597444312400667625032782807193822674752118564462890625) (3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049) := by simp only [q11EdgeS005G028082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E2LogP4 = N3.frac (44846700013326149489633808408867693992761820309727748251504476006122074284012812890625) (656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761) := by simp only [q11EdgeS005G028082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge10 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge9.trans hBridge8
  have hInt11 : (656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44846700013326149489633808408867693992761820309727748251504476006122074284012812890625 : Int) * (2587811406983322705025 : Int) * (3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049 : Int) = (116054801860044540015884021027400769740687092093132415597444312400667625032782807193822674752118564462890625 : Int) * 656592833122757702582677374110118895502105323033859262224656571614072387824130967783387917595701761 * 5062022072116788592942209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E2LogP4 * (q11EdgeS005G028082E2LogY ^ 2)) = N3.frac (116054801860044540015884021027400769740687092093132415597444312400667625032782807193822674752118564462890625) (3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (116054801860044540015884021027400769740687092093132415597444312400667625032782807193822674752118564462890625 : Int) * 3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049 = (116054801860044540015884021027400769740687092093132415597444312400667625032782807193822674752118564462890625 : Int) * 3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E2LogP4 * (q11EdgeS005G028082E2LogY ^ 2)) = q11EdgeS005G028082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 4 q11EdgeS005G028082E2LogP4 q11EdgeS005G028082E2LogP5 q11EdgeS005G028082E2LogP4_exact hBridge19
theorem q11EdgeS005G028082E2LogP6_exact : (q11EdgeS005G028082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082E2LogP6 := by
  have hBridge1 : q11EdgeS005G028082E2LogP6 = N3.frac (300327940088612598017287489343252482491467423741760078550518952211066364821392113040051564738103385788848621262638195605712890625) (16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241) := by simp only [q11EdgeS005G028082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E2LogP5 = N3.frac (116054801860044540015884021027400769740687092093132415597444312400667625032782807193822674752118564462890625) (3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049) := by simp only [q11EdgeS005G028082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge10 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge9.trans hBridge8
  have hInt11 : (3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (116054801860044540015884021027400769740687092093132415597444312400667625032782807193822674752118564462890625 : Int) * (2587811406983322705025 : Int) * (16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241 : Int) = (300327940088612598017287489343252482491467423741760078550518952211066364821392113040051564738103385788848621262638195605712890625 : Int) * 3323687413661094729097869784545969273881218572407292616847820134002069023255281138382212283617965337421300972369039072530049 * 5062022072116788592942209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E2LogP5 * (q11EdgeS005G028082E2LogY ^ 2)) = N3.frac (300327940088612598017287489343252482491467423741760078550518952211066364821392113040051564738103385788848621262638195605712890625) (16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (300327940088612598017287489343252482491467423741760078550518952211066364821392113040051564738103385788848621262638195605712890625 : Int) * 16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241 = (300327940088612598017287489343252482491467423741760078550518952211066364821392113040051564738103385788848621262638195605712890625 : Int) * 16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E2LogP5 * (q11EdgeS005G028082E2LogY ^ 2)) = q11EdgeS005G028082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2LogY ^ 2) 5 q11EdgeS005G028082E2LogP5 q11EdgeS005G028082E2LogP6 q11EdgeS005G028082E2LogP5_exact hBridge19
def q11EdgeS005G028082E2LogPositive : QI := ⟨((196746948489 : Rat) / 137438953472), ((786987793957 : Rat) / 549755813888)⟩
theorem q11EdgeS005G028082E2LogPositive_exact : logPos q11EdgeS005G028082E2LogArgument q11EdgeS005G028082E2LogK = q11EdgeS005G028082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082E2LogArgument q11EdgeS005G028082E2LogK q11EdgeS005G028082E2LogDown q11EdgeS005G028082E2LogUp q11EdgeS005G028082E2LogY q11EdgeS005G028082E2LogH0 q11EdgeS005G028082E2LogP6 q11EdgeS005G028082E2LogPositive
    q11EdgeS005G028082E2LogDown_exact q11EdgeS005G028082E2LogUp_exact q11EdgeS005G028082E2LogY_exact q11EdgeS005G028082E2LogH0_exact q11EdgeS005G028082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E2LogDown = N3.frac (1150382163521) (1099511627776) := by simp only [q11EdgeS005G028082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082E2LogUp = N3.frac (575191081761) (549755813888) := by simp only [q11EdgeS005G028082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082E2LogY = N3.frac (50870535745) (2249893791297) := by simp only [q11EdgeS005G028082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082E2LogH0 = N3.frac (255967555453302039664951249964615480191319395864867621668458671751844210436908346294391084336150284742290038046993925202414748) (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773) := by simp only [q11EdgeS005G028082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082E2LogP6 = N3.frac (300327940088612598017287489343252482491467423741760078550518952211066364821392113040051564738103385788848621262638195605712890625) (16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241) := by simp only [q11EdgeS005G028082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1150382163521 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2249893791297 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2249893791297 ≤ (50870535745 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G028082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50870535745 : Int) * (255967555453302039664951249964615480191319395864867621668458671751844210436908346294391084336150284742290038046993925202414748 : Int) * (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 : Int) = (13021206679247471087057310385007401770252852766055553537778463400407412676702048097457659948731442655674593493627014461807295798449167260 : Int) * 2249893791297 * 255923930851904294140535973410039634088853830075361531497282150318159314790656647655430345838583330981440174872416008584813773 := by decide +kernel
  have hBridge21 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0) = N3.frac (13021206679247471087057310385007401770252852766055553537778463400407412676702048097457659948731442655674593493627014461807295798449167260) (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (13021206679247471087057310385007401770252852766055553537778463400407412676702048097457659948731442655674593493627014461807295798449167260 : Int) * (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 : Int) = (26042413358494942174114620770014803540505705532111107075556926800814825353404096194915319897462885311349186987254028923614591596898334520 : Int) * 1 * 575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) = N3.frac (26042413358494942174114620770014803540505705532111107075556926800814825353404096194915319897462885311349186987254028923614591596898334520) (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (37853515943011464648200841663309997007705148930370699621233439914957455017992393082518507530418255252850344935597161360024120872486321711474165415861422824288577 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50870535745 : Int) * (300327940088612598017287489343252482491467423741760078550518952211066364821392113040051564738103385788848621262638195605712890625 : Int) * (37853515943011464648200841663309997007705148930370699621233439914957455017992393082518507530418255252850344935597161360024120872486321711474165415861422824288577 : Int) = (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625 : Int) * 2249893791297 * 16824579048769224622797486510481749008965583422381168456136351408547426250332635140006799944911815470320365776284776068555114466790158235890472938241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) = N3.frac (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625) (37853515943011464648200841663309997007705148930370699621233439914957455017992393082518507530418255252850344935597161360024120872486321711474165415861422824288577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2249893791297 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (50870535745 : Int) * (50870535745 : Int) * (5062022072116788592942209 : Int) = (2587811406983322705025 : Int) * 2249893791297 * 2249893791297 := by decide +kernel
  have hBridge36 : (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) = N3.frac (2587811406983322705025) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G028082E2LogY ^ 2) = (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogY) := pow_two q11EdgeS005G028082E2LogY
  have hBridge38 : (q11EdgeS005G028082E2LogY ^ 2) = N3.frac (2587811406983322705025) (5062022072116788592942209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5062022072116788592942209 - (2587811406983322705025 : Int) * 1) * (5062022072116788592942209 : Int) = (5059434260709805270237184 : Int) * 1 * 5062022072116788592942209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2)) = N3.frac (5059434260709805270237184) (5062022072116788592942209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37853515943011464648200841663309997007705148930370699621233439914957455017992393082518507530418255252850344935597161360024120872486321711474165415861422824288577 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5062022072116788592942209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (37834164435065394574148261077927422193310337582310042351076812775164324607441701582493709511897235292243571530752866133799332886053547406475147422315091173834752 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5059434260709805270237184 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625 : Int) * 5062022072116788592942209 * (37834164435065394574148261077927422193310337582310042351076812775164324607441701582493709511897235292243571530752866133799332886053547406475147422315091173834752 : Int) = (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625 : Int) * 37853515943011464648200841663309997007705148930370699621233439914957455017992393082518507530418255252850344935597161360024120872486321711474165415861422824288577 * (5059434260709805270237184 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))) = N3.frac (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625) (37834164435065394574148261077927422193310337582310042351076812775164324607441701582493709511897235292243571530752866133799332886053547406475147422315091173834752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (37834164435065394574148261077927422193310337582310042351076812775164324607441701582493709511897235292243571530752866133799332886053547406475147422315091173834752 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625 : Int) * (18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376 : Int) = (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625 : Int) * 1 * 37834164435065394574148261077927422193310337582310042351076812775164324607441701582493709511897235292243571530752866133799332886053547406475147422315091173834752 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2)))) = N3.frac (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625) (18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G028082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G028082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G028082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G028082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((575191081761 : Int) * 1099511627776 - (1150382163521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G028082E2LogUp - q11EdgeS005G028082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1150382163521 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1150382163521 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1150382163521 : Int) = (1 : Int) * 1099511627776 * (1150382163521 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G028082E2LogUp - q11EdgeS005G028082E2LogDown) / q11EdgeS005G028082E2LogDown) = N3.frac (1) (1150382163521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (485538443583339230368236017166735251480815998972978876838819097281275499128835170308669272069347852917125834644661782050424772037687191716431058586377003397545984 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((26042413358494942174114620770014803540505705532111107075556926800814825353404096194915319897462885311349186987254028923614591596898334520 : Int) * 18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376 - (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625 : Int) * 575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581) * (485538443583339230368236017166735251480815998972978876838819097281275499128835170308669272069347852917125834644661782050424772037687191716431058586377003397545984 : Int) = (21959979729589335786939427104950426620577181362968395158933525261425997621348764886431758167637686064228773444726626004279880828260479508364792197068453156605905 : Int) * 575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 * 18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) = N3.frac (21959979729589335786939427104950426620577181362968395158933525261425997621348764886431758167637686064228773444726626004279880828260479508364792197068453156605905) (485538443583339230368236017166735251480815998972978876838819097281275499128835170308669272069347852917125834644661782050424772037687191716431058586377003397545984) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G028082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (485538443583339230368236017166735251480815998972978876838819097281275499128835170308669272069347852917125834644661782050424772037687191716431058586377003397545984 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (231522771636647811111562737067573190441520690428246916217240856781614064754884324220976482424425054987490575144129649186336885470241161211219338696659566592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((21959979729589335786939427104950426620577181362968395158933525261425997621348764886431758167637686064228773444726626004279880828260479508364792197068453156605905 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 485538443583339230368236017166735251480815998972978876838819097281275499128835170308669272069347852917125834644661782050424772037687191716431058586377003397545984) * (231522771636647811111562737067573190441520690428246916217240856781614064754884324220976482424425054987490575144129649186336885470241161211219338696659566592000000000000000000000 : Int) = (331430047119188618118957857132573988115042036570200180286817689757435295199366922633749425846690920512262413115064202139469155074821172799559009716807385752925964372994676846853 : Int) * 485538443583339230368236017166735251480815998972978876838819097281275499128835170308669272069347852917125834644661782050424772037687191716431058586377003397545984 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) + ((q11EdgeS005G028082E2LogK : Rat) * L2.lo)) = N3.frac (331430047119188618118957857132573988115042036570200180286817689757435295199366922633749425846690920512262413115064202139469155074821172799559009716807385752925964372994676846853) (231522771636647811111562737067573190441520690428246916217240856781614064754884324220976482424425054987490575144129649186336885470241161211219338696659566592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((26042413358494942174114620770014803540505705532111107075556926800814825353404096194915319897462885311349186987254028923614591596898334520 : Int) * 18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376 + (15277843211499985634895739354577231985142180236958267725118182146752998296213838027065023740652869850277148810335003362562719528746337890625 : Int) * 575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581) * (1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952 : Int) = (65879939188768007363171069169422277649505487949510079202512471540769566093714494709895236240529989248854333990240419969782323401573029042929035398632295504973965 : Int) * 575801663068022219376045143347128453903205945917514559328368418230648115540806172865652466888874137325299434984890726821082759313673133581 * 18917082217532697287074130538963711096655168791155021175538406387582162303720850791246854755948617646121785765376433066899666443026773703237573711157545586917376 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) = N3.frac (65879939188768007363171069169422277649505487949510079202512471540769566093714494709895236240529989248854333990240419969782323401573029042929035398632295504973965) (1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1150382163521 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((65879939188768007363171069169422277649505487949510079202512471540769566093714494709895236240529989248854333990240419969782323401573029042929035398632295504973965 : Int) * 1150382163521 + (1 : Int) * 1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952) * (1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952 : Int) = (65879939190034208610843167194700460774751208876243039503193928050680193463360515236554713675887634021712925880709475450956023971598101936144608141986783500865677 : Int) * 1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952 * 1150382163521 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) + ((q11EdgeS005G028082E2LogUp - q11EdgeS005G028082E2LogDown) / q11EdgeS005G028082E2LogDown)) = N3.frac (65879939190034208610843167194700460774751208876243039503193928050680193463360515236554713675887634021712925880709475450956023971598101936144608141986783500865677) (1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G028082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (694568314909943433334688211202719571324562071284740748651722570344842194264652972662929447273275164962471725432388947559010656410723483633658016089978699776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((65879939190034208610843167194700460774751208876243039503193928050680193463360515236554713675887634021712925880709475450956023971598101936144608141986783500865677 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952) * (694568314909943433334688211202719571324562071284740748651722570344842194264652972662929447273275164962471725432388947559010656410723483633658016089978699776000000000000000000000 : Int) = (994290141358169626164037819168674769051331993161269956112794458098790600993240049727719173387272958208692099450204396005246729376363158531272463426529729423955499869242601221361 : Int) * 1456615330750017691104708051500205754442447996918936630516457291843826497386505510926007816208043558751377503933985346151274316113061575149293175759131010192637952 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) + ((q11EdgeS005G028082E2LogUp - q11EdgeS005G028082E2LogDown) / q11EdgeS005G028082E2LogDown)) + ((q11EdgeS005G028082E2LogK : Rat) * L2.hi)) = N3.frac (994290141358169626164037819168674769051331993161269956112794458098790600993240049727719173387272958208692099450204396005246729376363158531272463426529729423955499869242601221361) (694568314909943433334688211202719571324562071284740748651722570344842194264652972662929447273275164962471725432388947559010656410723483633658016089978699776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (231522771636647811111562737067573190441520690428246916217240856781614064754884324220976482424425054987490575144129649186336885470241161211219338696659566592000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1573975587912 : Int) * 231522771636647811111562737067573190441520690428246916217240856781614064754884324220976482424425054987490575144129649186336885470241161211219338696659566592000000000000000000000 ≤ (331430047119188618118957857132573988115042036570200180286817689757435295199366922633749425846690920512262413115064202139469155074821172799559009716807385752925964372994676846853 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (331430047119188618118957857132573988115042036570200180286817689757435295199366922633749425846690920512262413115064202139469155074821172799559009716807385752925964372994676846853 : Int) * 1099511627776 < ((1573975587912 : Int)+1) * 231522771636647811111562737067573190441520690428246916217240856781614064754884324220976482424425054987490575144129649186336885470241161211219338696659566592000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) + ((q11EdgeS005G028082E2LogK : Rat) * L2.lo))) = N3.frac (1573975587912) 1099511627776 := root129_rdn_cert (1573975587912 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (694568314909943433334688211202719571324562071284740748651722570344842194264652972662929447273275164962471725432388947559010656410723483633658016089978699776000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1573975587914 : Int)-1) * 694568314909943433334688211202719571324562071284740748651722570344842194264652972662929447273275164962471725432388947559010656410723483633658016089978699776000000000000000000000 < (994290141358169626164037819168674769051331993161269956112794458098790600993240049727719173387272958208692099450204396005246729376363158531272463426529729423955499869242601221361 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (994290141358169626164037819168674769051331993161269956112794458098790600993240049727719173387272958208692099450204396005246729376363158531272463426529729423955499869242601221361 : Int) * 1099511627776 ≤ (1573975587914 : Int) * 694568314909943433334688211202719571324562071284740748651722570344842194264652972662929447273275164962471725432388947559010656410723483633658016089978699776000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) + ((q11EdgeS005G028082E2LogUp - q11EdgeS005G028082E2LogDown) / q11EdgeS005G028082E2LogDown)) + ((q11EdgeS005G028082E2LogK : Rat) * L2.hi))) = N3.frac (1573975587914) 1099511627776 := root129_rup_cert (1573975587914 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G028082E2LogPositive.lo = N3.frac (196746948489) (137438953472) := by simp only [q11EdgeS005G028082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G028082E2LogPositive.hi = N3.frac (786987793957) (549755813888) := by simp only [q11EdgeS005G028082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1573975587912 : Int) * 137438953472 = (196746948489 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) + ((q11EdgeS005G028082E2LogK : Rat) * L2.lo))) = q11EdgeS005G028082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1573975587914 : Int) * 549755813888 = (786987793957 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082E2LogY * q11EdgeS005G028082E2LogP6) / ((1 : Rat) - (q11EdgeS005G028082E2LogY ^ 2))))) + ((q11EdgeS005G028082E2LogUp - q11EdgeS005G028082E2LogDown) / q11EdgeS005G028082E2LogDown)) + ((q11EdgeS005G028082E2LogK : Rat) * L2.hi))) = q11EdgeS005G028082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G028082E2LogValue : QI := ⟨((196746948489 : Rat) / 137438953472), ((786987793957 : Rat) / 549755813888)⟩
theorem q11EdgeS005G028082E2LogValue_exact : logI q11EdgeS005G028082E2LogArgument = q11EdgeS005G028082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082E2LogArgument q11EdgeS005G028082E2LogK q11EdgeS005G028082E2LogPositive q11EdgeS005G028082E2LogValue q11EdgeS005G028082E2LogK_exact q11EdgeS005G028082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E2LogArgument = N3.frac (1086672612267000926340532985494333069873277921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (1086672612267000926340532985494333069873277921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082E2LogPositive.lo = N3.frac (196746948489) (137438953472) := by simp only [q11EdgeS005G028082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082E2LogPositive.hi = N3.frac (786987793957) (549755813888) := by simp only [q11EdgeS005G028082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082E2LogValue.lo = N3.frac (196746948489) (137438953472) := by simp only [q11EdgeS005G028082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082E2LogValue.hi = N3.frac (786987793957) (549755813888) := by simp only [q11EdgeS005G028082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (196746948489 : Int) * 137438953472 = (196746948489 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082E2LogPositive.lo = q11EdgeS005G028082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (786987793957 : Int) * 549755813888 = (786987793957 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082E2LogPositive.hi = q11EdgeS005G028082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082E2AtanMagnitude : Rat := ((31452161881164754784911 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082E2AtanReduced : Rat := ((9870872568725000000000 : Rat) / 31452161881164754784911)
def q11EdgeS005G028082E2AtanRatio : Rat := ((8031328393735245215089 : Rat) / 135679520093384019139644)
def q11EdgeS005G028082E2AtanDown : Rat := ((32541900757 : Rat) / 549755813888)
def q11EdgeS005G028082E2AtanUp : Rat := ((65083801515 : Rat) / 1099511627776)
def q11EdgeS005G028082E2AtanIndex : Nat := 1
theorem q11EdgeS005G028082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082E2AtanArgument = q11EdgeS005G028082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082E2AtanArgument = N3.frac (-31452161881164754784911) (9870872568725000000000) := by simp only [q11EdgeS005G028082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-31452161881164754784911 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082E2AtanArgument) = N3.frac (31452161881164754784911) (9870872568725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-31452161881164754784911) (9870872568725000000000))
  have hBridge8 : q11EdgeS005G028082E2AtanMagnitude = N3.frac (31452161881164754784911) (9870872568725000000000) := by simp only [q11EdgeS005G028082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (31452161881164754784911 : Int) * 9870872568725000000000 = (31452161881164754784911 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082E2AtanArgument) = q11EdgeS005G028082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082E2AtanMagnitude = q11EdgeS005G028082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G028082E2AtanMagnitude = N3.frac (31452161881164754784911) (9870872568725000000000) := by simp only [q11EdgeS005G028082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9870872568725000000000 < (31452161881164754784911 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9870872568725000000000 * (31452161881164754784911 : Int) = (9870872568725000000000 : Int) * 1 * (31452161881164754784911 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082E2AtanMagnitude) = N3.frac (9870872568725000000000) (31452161881164754784911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082E2AtanReduced = N3.frac (9870872568725000000000) (31452161881164754784911) := by simp only [q11EdgeS005G028082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9870872568725000000000 : Int) * 31452161881164754784911 = (9870872568725000000000 : Int) * 31452161881164754784911 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082E2AtanMagnitude) = q11EdgeS005G028082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082E2AtanIndex_exact : atIdx q11EdgeS005G028082E2AtanReduced = q11EdgeS005G028082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G028082E2AtanReduced = N3.frac (9870872568725000000000) (31452161881164754784911) := by simp only [q11EdgeS005G028082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (31452161881164754784911 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 31452161881164754784911 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (31452161881164754784911 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9870872568725000000000 : Int) * 8 < (3 : Int) * 31452161881164754784911 := by decide +kernel
  have hBridge25 : q11EdgeS005G028082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G028082E2AtanIndex]
theorem q11EdgeS005G028082E2AtanRatio_exact : (q11EdgeS005G028082E2AtanReduced - (q11EdgeS005G028082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082E2AtanReduced * ((q11EdgeS005G028082E2AtanIndex : Rat) / 4)) = q11EdgeS005G028082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G028082E2AtanReduced = N3.frac (9870872568725000000000) (31452161881164754784911) := by simp only [q11EdgeS005G028082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G028082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G028082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G028082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (125808647524659019139644 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9870872568725000000000 : Int) * 4 - (1 : Int) * 31452161881164754784911) * (125808647524659019139644 : Int) = (8031328393735245215089 : Int) * 31452161881164754784911 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082E2AtanReduced - ((q11EdgeS005G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (8031328393735245215089) (125808647524659019139644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9870872568725000000000 : Int) * (1 : Int) * (31452161881164754784911 : Int) = (2467718142181250000000 : Int) * 31452161881164754784911 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082E2AtanReduced * ((q11EdgeS005G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2467718142181250000000) (31452161881164754784911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 31452161881164754784911 + (2467718142181250000000 : Int) * 1) * (31452161881164754784911 : Int) = (33919880023346004784911 : Int) * 1 * 31452161881164754784911 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082E2AtanReduced * ((q11EdgeS005G028082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33919880023346004784911) (31452161881164754784911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125808647524659019139644 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (31452161881164754784911 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135679520093384019139644 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33919880023346004784911 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (8031328393735245215089 : Int) * 31452161881164754784911 * (135679520093384019139644 : Int) = (8031328393735245215089 : Int) * 125808647524659019139644 * (33919880023346004784911 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082E2AtanReduced - ((q11EdgeS005G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082E2AtanReduced * ((q11EdgeS005G028082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8031328393735245215089) (135679520093384019139644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082E2AtanRatio = N3.frac (8031328393735245215089) (135679520093384019139644) := by simp only [q11EdgeS005G028082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (135679520093384019139644 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (135679520093384019139644 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (8031328393735245215089 : Int) * 135679520093384019139644 = (8031328393735245215089 : Int) * 135679520093384019139644 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082E2AtanReduced - ((q11EdgeS005G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082E2AtanReduced * ((q11EdgeS005G028082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082E2AtanDown_exact : rdn q11EdgeS005G028082E2AtanRatio = q11EdgeS005G028082E2AtanDown := by
  have hBridge1 : q11EdgeS005G028082E2AtanRatio = N3.frac (8031328393735245215089) (135679520093384019139644) := by simp only [q11EdgeS005G028082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (135679520093384019139644 : Nat) := by decide +kernel
  have hInt3 : (65083801514 : Int) * 135679520093384019139644 ≤ (8031328393735245215089 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8031328393735245215089 : Int) * 1099511627776 < ((65083801514 : Int)+1) * 135679520093384019139644 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082E2AtanRatio) = N3.frac (65083801514) 1099511627776 := root129_rdn_cert (65083801514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65083801514 : Int) * 549755813888 = (32541900757 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082E2AtanRatio) = q11EdgeS005G028082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082E2AtanUp_exact : rup q11EdgeS005G028082E2AtanRatio = q11EdgeS005G028082E2AtanUp := by
  have hBridge1 : q11EdgeS005G028082E2AtanRatio = N3.frac (8031328393735245215089) (135679520093384019139644) := by simp only [q11EdgeS005G028082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (135679520093384019139644 : Nat) := by decide +kernel
  have hInt3 : ((65083801515 : Int)-1) * 135679520093384019139644 < (8031328393735245215089 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8031328393735245215089 : Int) * 1099511627776 ≤ (65083801515 : Int) * 135679520093384019139644 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082E2AtanRatio) = N3.frac (65083801515) 1099511627776 := root129_rup_cert (65083801515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082E2AtanUp = N3.frac (65083801515) (1099511627776) := by simp only [q11EdgeS005G028082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65083801515 : Int) * 1099511627776 = (65083801515 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082E2AtanRatio) = q11EdgeS005G028082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082E2AtanH0 : Rat := ((8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G028082E2AtanH1 : Rat := ((9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G028082E2AtanH2 : Rat := ((19083889200148279848311328558375733760828036272149844890368153722336261837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G028082E2AtanH3 : Rat := ((9018467746166096409163481430500857106476375638415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G028082E2AtanH4 : Rat := ((3315015226196324295884543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G028082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082E2AtanP1 : Rat := ((1058975304878437173049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G028082E2AtanP2 : Rat := ((1121428696342378961520582630786318771956401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G028082E2AtanP3 : Rat := ((1187565295608599102650488114867654637188781601743646193520236649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G028082E2AtanP4 : Rat := ((1257602320980167600828945666897814431908315428357053712623886166960282559721044872801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G028082E2AtanP5 : Rat := ((1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G028082E2AtanP6 : Rat := ((1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G028082E2AtanH6_exact : hsum (-q11EdgeS005G028082E2AtanDown ^ 2) 6 0 = q11EdgeS005G028082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge8 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (-1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082E2AtanH5_exact : hsum (-q11EdgeS005G028082E2AtanDown ^ 2) 5 1 = q11EdgeS005G028082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge8 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (-1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1058975304878437173049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH6)) = q11EdgeS005G028082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E2AtanDown ^ 2) 5 0 q11EdgeS005G028082E2AtanH6 q11EdgeS005G028082E2AtanH5 q11EdgeS005G028082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_01115d09de700762 : q11EdgeS005G028082E2AtanH4 = N3.frac (3315015226196324295884543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanH4_exact : hsum (-q11EdgeS005G028082E2AtanDown ^ 2) 4 2 = q11EdgeS005G028082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge8 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (-1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E2AtanH4 = N3.frac (3315015226196324295884543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_01115d09de700762
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1058975304878437173049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1058975304878437173049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH5) = N3.frac (-1058975304878437173049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1058975304878437173049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315015226196324295884543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH5)) = N3.frac (3315015226196324295884543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315015226196324295884543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315015226196324295884543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH5)) = q11EdgeS005G028082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E2AtanDown ^ 2) 4 1 q11EdgeS005G028082E2AtanH5 q11EdgeS005G028082E2AtanH4 q11EdgeS005G028082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43b4c1fc35c8dd09 : q11EdgeS005G028082E2AtanH3 = N3.frac (9018467746166096409163481430500857106476375638415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanH3_exact : hsum (-q11EdgeS005G028082E2AtanDown ^ 2) 3 3 = q11EdgeS005G028082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge8 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (-1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E2AtanH3 = N3.frac (9018467746166096409163481430500857106476375638415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_43b4c1fc35c8dd09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E2AtanH4 = N3.frac (3315015226196324295884543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_01115d09de700762
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1058975304878437173049 : Int) * (3315015226196324295884543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3510519259837913888831210275877725377815281607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH4) = N3.frac (-3510519259837913888831210275877725377815281607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3510519259837913888831210275877725377815281607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9018467746166096409163481430500857106476375638415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH4)) = N3.frac (9018467746166096409163481430500857106476375638415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9018467746166096409163481430500857106476375638415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9018467746166096409163481430500857106476375638415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH4)) = q11EdgeS005G028082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E2AtanDown ^ 2) 3 2 q11EdgeS005G028082E2AtanH4 q11EdgeS005G028082E2AtanH3 q11EdgeS005G028082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c6863b163ee3c77 : q11EdgeS005G028082E2AtanH2 = N3.frac (19083889200148279848311328558375733760828036272149844890368153722336261837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanH2_exact : hsum (-q11EdgeS005G028082E2AtanDown ^ 2) 2 4 = q11EdgeS005G028082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge8 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (-1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E2AtanH2 = N3.frac (19083889200148279848311328558375733760828036272149844890368153722336261837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c6863b163ee3c77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E2AtanH3 = N3.frac (9018467746166096409163481430500857106476375638415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_43b4c1fc35c8dd09
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1058975304878437173049 : Int) * (9018467746166096409163481430500857106476375638415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-9550334631032594091562938371236158673287559741293328108472685207077335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH3) = N3.frac (-9550334631032594091562938371236158673287559741293328108472685207077335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-9550334631032594091562938371236158673287559741293328108472685207077335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19083889200148279848311328558375733760828036272149844890368153722336261837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH3)) = N3.frac (19083889200148279848311328558375733760828036272149844890368153722336261837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19083889200148279848311328558375733760828036272149844890368153722336261837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19083889200148279848311328558375733760828036272149844890368153722336261837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH3)) = q11EdgeS005G028082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E2AtanDown ^ 2) 2 3 q11EdgeS005G028082E2AtanH3 q11EdgeS005G028082E2AtanH2 q11EdgeS005G028082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d1456d75144e60f : q11EdgeS005G028082E2AtanH1 = N3.frac (9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanH1_exact : hsum (-q11EdgeS005G028082E2AtanDown ^ 2) 1 5 = q11EdgeS005G028082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge8 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (-1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E2AtanH1 = N3.frac (9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d1456d75144e60f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E2AtanH2 = N3.frac (19083889200148279848311328558375733760828036272149844890368153722336261837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c6863b163ee3c77
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1058975304878437173049 : Int) * (19083889200148279848311328558375733760828036272149844890368153722336261837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-20209367383993339177201159748320562400856933139045758002659804415248612753767205783876543631013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH2) = N3.frac (-20209367383993339177201159748320562400856933139045758002659804415248612753767205783876543631013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-20209367383993339177201159748320562400856933139045758002659804415248612753767205783876543631013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH2)) = N3.frac (9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH2)) = q11EdgeS005G028082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E2AtanDown ^ 2) 1 4 q11EdgeS005G028082E2AtanH2 q11EdgeS005G028082E2AtanH1 q11EdgeS005G028082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_889506c235f05577 : q11EdgeS005G028082E2AtanH0 = N3.frac (8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanH0_exact : hsum (-q11EdgeS005G028082E2AtanDown ^ 2) 0 6 = q11EdgeS005G028082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge8 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (-1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E2AtanH0 = N3.frac (8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_889506c235f05577
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E2AtanH1 = N3.frac (9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d1456d75144e60f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1058975304878437173049 : Int) * (9616763392337300196628463178633838392154313861087258731406844324626406790670607150765034434539867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-10183914945344186194509775823049754351626983431052252514721984961881794136792921005597361025341805142756909010568444483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH1) = N3.frac (-10183914945344186194509775823049754351626983431052252514721984961881794136792921005597361025341805142756909010568444483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-10183914945344186194509775823049754351626983431052252514721984961881794136792921005597361025341805142756909010568444483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH1)) = N3.frac (8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082E2AtanDown ^ 2)) * q11EdgeS005G028082E2AtanH1)) = q11EdgeS005G028082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E2AtanDown ^ 2) 0 5 q11EdgeS005G028082E2AtanH1 q11EdgeS005G028082E2AtanH0 q11EdgeS005G028082E2AtanH1_exact hBridge33
theorem q11EdgeS005G028082E2AtanP0_exact : (q11EdgeS005G028082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G028082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_128f535ce5aae678 : q11EdgeS005G028082E2AtanP1 = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanP1_exact : (q11EdgeS005G028082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G028082E2AtanP1 = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_128f535ce5aae678
  have hBridge2 : q11EdgeS005G028082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge10 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1058975304878437173049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E2AtanP0 * (q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1058975304878437173049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1058975304878437173049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E2AtanP0 * (q11EdgeS005G028082E2AtanDown ^ 2)) = q11EdgeS005G028082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2AtanDown ^ 2) 0 q11EdgeS005G028082E2AtanP0 q11EdgeS005G028082E2AtanP1 q11EdgeS005G028082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_add7b24b4a3ad0ef : q11EdgeS005G028082E2AtanP2 = N3.frac (1121428696342378961520582630786318771956401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanP2_exact : (q11EdgeS005G028082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G028082E2AtanP2 = N3.frac (1121428696342378961520582630786318771956401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_add7b24b4a3ad0ef
  have hBridge2 : q11EdgeS005G028082E2AtanP1 = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_128f535ce5aae678
  have hBridge3 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge10 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1058975304878437173049 : Int) * (1058975304878437173049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1121428696342378961520582630786318771956401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E2AtanP1 * (q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (1121428696342378961520582630786318771956401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1121428696342378961520582630786318771956401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1121428696342378961520582630786318771956401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E2AtanP1 * (q11EdgeS005G028082E2AtanDown ^ 2)) = q11EdgeS005G028082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2AtanDown ^ 2) 1 q11EdgeS005G028082E2AtanP1 q11EdgeS005G028082E2AtanP2 q11EdgeS005G028082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e65fc03de26317d : q11EdgeS005G028082E2AtanP3 = N3.frac (1187565295608599102650488114867654637188781601743646193520236649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanP3_exact : (q11EdgeS005G028082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G028082E2AtanP3 = N3.frac (1187565295608599102650488114867654637188781601743646193520236649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e65fc03de26317d
  have hBridge2 : q11EdgeS005G028082E2AtanP2 = N3.frac (1121428696342378961520582630786318771956401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_add7b24b4a3ad0ef
  have hBridge3 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge10 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1121428696342378961520582630786318771956401 : Int) * (1058975304878437173049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1187565295608599102650488114867654637188781601743646193520236649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E2AtanP2 * (q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (1187565295608599102650488114867654637188781601743646193520236649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1187565295608599102650488114867654637188781601743646193520236649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1187565295608599102650488114867654637188781601743646193520236649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E2AtanP2 * (q11EdgeS005G028082E2AtanDown ^ 2)) = q11EdgeS005G028082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2AtanDown ^ 2) 2 q11EdgeS005G028082E2AtanP2 q11EdgeS005G028082E2AtanP3 q11EdgeS005G028082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_199cdc48122348d6 : q11EdgeS005G028082E2AtanP4 = N3.frac (1257602320980167600828945666897814431908315428357053712623886166960282559721044872801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanP4_exact : (q11EdgeS005G028082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G028082E2AtanP4 = N3.frac (1257602320980167600828945666897814431908315428357053712623886166960282559721044872801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_199cdc48122348d6
  have hBridge2 : q11EdgeS005G028082E2AtanP3 = N3.frac (1187565295608599102650488114867654637188781601743646193520236649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e65fc03de26317d
  have hBridge3 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge10 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1187565295608599102650488114867654637188781601743646193520236649 : Int) * (1058975304878437173049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1257602320980167600828945666897814431908315428357053712623886166960282559721044872801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E2AtanP3 * (q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (1257602320980167600828945666897814431908315428357053712623886166960282559721044872801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1257602320980167600828945666897814431908315428357053712623886166960282559721044872801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1257602320980167600828945666897814431908315428357053712623886166960282559721044872801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E2AtanP3 * (q11EdgeS005G028082E2AtanDown ^ 2)) = q11EdgeS005G028082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2AtanDown ^ 2) 3 q11EdgeS005G028082E2AtanP3 q11EdgeS005G028082E2AtanP4 q11EdgeS005G028082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7286ff5203fe8ca9 : q11EdgeS005G028082E2AtanP5 = N3.frac (1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanP5_exact : (q11EdgeS005G028082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G028082E2AtanP5 = N3.frac (1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7286ff5203fe8ca9
  have hBridge2 : q11EdgeS005G028082E2AtanP4 = N3.frac (1257602320980167600828945666897814431908315428357053712623886166960282559721044872801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_199cdc48122348d6
  have hBridge3 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge10 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1257602320980167600828945666897814431908315428357053712623886166960282559721044872801 : Int) * (1058975304878437173049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E2AtanP4 * (q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E2AtanP4 * (q11EdgeS005G028082E2AtanDown ^ 2)) = q11EdgeS005G028082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2AtanDown ^ 2) 4 q11EdgeS005G028082E2AtanP4 q11EdgeS005G028082E2AtanP5 q11EdgeS005G028082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1375735a1155ee32 : q11EdgeS005G028082E2AtanP6 = N3.frac (1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanP6_exact : (q11EdgeS005G028082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G028082E2AtanP6 = N3.frac (1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1375735a1155ee32
  have hBridge2 : q11EdgeS005G028082E2AtanP5 = N3.frac (1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7286ff5203fe8ca9
  have hBridge3 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32541900757 : Int) * (32541900757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1058975304878437173049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E2AtanDown ^ 2) = (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanDown) := pow_two q11EdgeS005G028082E2AtanDown
  have hBridge10 : (q11EdgeS005G028082E2AtanDown ^ 2) = N3.frac (1058975304878437173049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1331769801275803190720462919668995475606629757994435683111970245234136588303458686595692478599786230340249 : Int) * (1058975304878437173049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E2AtanP5 * (q11EdgeS005G028082E2AtanDown ^ 2)) = N3.frac (1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E2AtanP5 * (q11EdgeS005G028082E2AtanDown ^ 2)) = q11EdgeS005G028082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E2AtanDown ^ 2) 5 q11EdgeS005G028082E2AtanP5 q11EdgeS005G028082E2AtanP6 q11EdgeS005G028082E2AtanP5_exact hBridge19
def q11EdgeS005G028082E2AtanSeries : QI := ⟨((1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203 : Rat) / (45045 * 2 ^ 507)), ((1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G028082E2AtanShifted : QI := ⟨((547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G028082E2AtanPositive : QI := ⟨((2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G028082E2AtanValue : QI := ⟨((-1392743991335 : Rat) / 1099511627776), ((-1392743991333 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_389e4b4910fd282a : q11EdgeS005G028082E2AtanSeries.lo = N3.frac (1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b1e9d3633b7616e : q11EdgeS005G028082E2AtanSeries.hi = N3.frac (1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanSeries_exact : atser q11EdgeS005G028082E2AtanRatio = q11EdgeS005G028082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082E2AtanRatio q11EdgeS005G028082E2AtanDown q11EdgeS005G028082E2AtanUp q11EdgeS005G028082E2AtanH0 q11EdgeS005G028082E2AtanP6 q11EdgeS005G028082E2AtanSeries
    q11EdgeS005G028082E2AtanDown_exact q11EdgeS005G028082E2AtanUp_exact q11EdgeS005G028082E2AtanH0_exact q11EdgeS005G028082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E2AtanDown = N3.frac (32541900757) (549755813888) := by simp only [q11EdgeS005G028082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082E2AtanUp = N3.frac (65083801515) (1099511627776) := by simp only [q11EdgeS005G028082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082E2AtanH0 = N3.frac (8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_889506c235f05577
  have hBridge7 : q11EdgeS005G028082E2AtanP6 = N3.frac (1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1375735a1155ee32
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (32541900757 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (32541900757 : Int) * (8727604979167095523920490156784798043062855997187365200569491560363649465910428504181630323657937087362520914119871071677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (284012855078354675059359510240886268123639272173453509491247794239302955749993219034422573494938377912300794468625764416148167559489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanH0) = N3.frac (284012855078354675059359510240886268123639272173453509491247794239302955749993219034422573494938377912300794468625764416148167559489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32541900757 : Int) * (1410311331333939371122117267800579699905816496793063040806977445830704677932256216630741975218004688131327354246500684962749201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (45894211380741599440910931856482456261403922685693266239985301235360135052647129770693898272818462000730390544569007804590306740823045157 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanP6) = N3.frac (45894211380741599440910931856482456261403922685693266239985301235360135052647129770693898272818462000730390544569007804590306740823045157) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (45894211380741599440910931856482456261403922685693266239985301235360135052647129770693898272818462000730390544569007804590306740823045157 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (45894211380741599440910931856482456261403922685693266239985301235360135052647129770693898272818462000730390544569007804590306740823045157 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanP6) / (13 : Rat)) = N3.frac (45894211380741599440910931856482456261403922685693266239985301235360135052647129770693898272818462000730390544569007804590306740823045157) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((284012855078354675059359510240886268123639272173453509491247794239302955749993219034422573494938377912300794468625764416148167559489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (45894211380741599440910931856482456261403922685693266239985301235360135052647129770693898272818462000730390544569007804590306740823045157 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanH0) - ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanP6) / (13 : Rat))) = N3.frac (1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((284012855078354675059359510240886268123639272173453509491247794239302955749993219034422573494938377912300794468625764416148167559489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (45894211380741599440910931856482456261403922685693266239985301235360135052647129770693898272818462000730390544569007804590306740823045157 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1115889039221745328707891589018599964662493404826583446607350404401113513742535486323794360800702050705628853616677945236779904963175599159889153948222507213 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanH0) + ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanP6) / (13 : Rat))) = N3.frac (1115889039221745328707891589018599964662493404826583446607350404401113513742535486323794360800702050705628853616677945236779904963175599159889153948222507213) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((65083801515 : Int) * 549755813888 - (32541900757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082E2AtanUp - q11EdgeS005G028082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1115889039221745328707891589018599964662493404826583446607350404401113513742535486323794360800702050705628853616677945236779904963175599159889153948222507213 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanH0) + ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G028082E2AtanUp - q11EdgeS005G028082E2AtanDown)) = N3.frac (1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082E2AtanSeries.lo = N3.frac (1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_389e4b4910fd282a
  have hBridge52 : q11EdgeS005G028082E2AtanSeries.hi = N3.frac (1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b1e9d3633b7616e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanH0) - ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanP6) / (13 : Rat))) = q11EdgeS005G028082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanH0) + ((q11EdgeS005G028082E2AtanDown * q11EdgeS005G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G028082E2AtanUp - q11EdgeS005G028082E2AtanDown)) = q11EdgeS005G028082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_28b1f649298bba32 : q11EdgeS005G028082E2AtanShifted.lo = N3.frac (547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce5e3804fc27f132 : q11EdgeS005G028082E2AtanShifted.hi = N3.frac (547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanShifted_exact : atanS q11EdgeS005G028082E2AtanReduced = q11EdgeS005G028082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082E2AtanReduced q11EdgeS005G028082E2AtanRatio q11EdgeS005G028082E2AtanIndex q11EdgeS005G028082E2AtanSeries q11EdgeS005G028082E2AtanShifted
    q11EdgeS005G028082E2AtanIndex_exact q11EdgeS005G028082E2AtanRatio_exact q11EdgeS005G028082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082E2AtanSeries.lo = N3.frac (1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_389e4b4910fd282a
  have hBridge9 : q11EdgeS005G028082E2AtanSeries.hi = N3.frac (1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b1e9d3633b7616e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1115889039221745010661006720479315839149735639403161555078166192546778470644397925278058445956092739796913822984736280175173431099951513349063440044519569203 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G028082E2AtanSeries.lo) = N3.frac (547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1115889039238910753933597627844598993863669329660866357170868913372115799539206002678181121342489061009888496663662125426277434422199702439243834223078688973 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G028082E2AtanSeries.hi) = N3.frac (547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082E2AtanShifted.lo = N3.frac (547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28b1f649298bba32
  have hBridge21 : q11EdgeS005G028082E2AtanShifted.hi = N3.frac (547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce5e3804fc27f132
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G028082E2AtanSeries.lo) = q11EdgeS005G028082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G028082E2AtanSeries.hi) = q11EdgeS005G028082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f2ce82fb5a3125a0 : q11EdgeS005G028082E2AtanPositive.lo = N3.frac (2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f494e4bbd4e33be4 : q11EdgeS005G028082E2AtanPositive.hi = N3.frac (2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E2AtanPositive_exact : atanP q11EdgeS005G028082E2AtanMagnitude = q11EdgeS005G028082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082E2AtanMagnitude q11EdgeS005G028082E2AtanReduced q11EdgeS005G028082E2AtanShifted q11EdgeS005G028082E2AtanPositive
    q11EdgeS005G028082E2AtanReduced_exact q11EdgeS005G028082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E2AtanMagnitude = N3.frac (31452161881164754784911) (9870872568725000000000) := by simp only [q11EdgeS005G028082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9870872568725000000000 < (31452161881164754784911 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082E2AtanShifted.lo = N3.frac (547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28b1f649298bba32
  have hBridge24 : q11EdgeS005G028082E2AtanShifted.hi = N3.frac (547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce5e3804fc27f132
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (547362763466540405483134579132299977119786464869067161464585866943210297842314239695865126769218154977292234923813889837594242824891386204081342357681200883200312252255549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082E2AtanShifted.hi) = N3.frac (2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (547362763464903352631425396714616406962656396327495906899492638325339599735927059226623926876953526191576921926569640917404137754968096847828233078357324683697146150564547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082E2AtanShifted.lo) = N3.frac (2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082E2AtanPositive.lo = N3.frac (2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2ce82fb5a3125a0
  have hBridge46 : q11EdgeS005G028082E2AtanPositive.hi = N3.frac (2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f494e4bbd4e33be4
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082E2AtanShifted.hi) = q11EdgeS005G028082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082E2AtanShifted.lo) = q11EdgeS005G028082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082E2AtanValue_exact : atanI q11EdgeS005G028082E2AtanArgument = q11EdgeS005G028082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082E2AtanArgument q11EdgeS005G028082E2AtanMagnitude q11EdgeS005G028082E2AtanPositive q11EdgeS005G028082E2AtanValue
    q11EdgeS005G028082E2AtanMagnitude_exact q11EdgeS005G028082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E2AtanArgument = N3.frac (-31452161881164754784911) (9870872568725000000000) := by simp only [q11EdgeS005G028082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-31452161881164754784911 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082E2AtanPositive.lo = N3.frac (2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2ce82fb5a3125a0
  have hBridge10 : q11EdgeS005G028082E2AtanPositive.hi = N3.frac (2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f494e4bbd4e33be4
  have hBridge11 : (-q11EdgeS005G028082E2AtanPositive.hi) = N3.frac (-2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1392743991335 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1324421361234650019723114716328151241807492191760334428744911326180090395901973711288829163020224820095297070645921074160650883995895094439208671238704857762046248969306112 rfl
  have hInt14 : (-2279953273944825276524665126702343958295742636738754845028434808837089853499649000642339833026539104930131485867896090380161787636022511929809568147127251477011900662762813 : Int) * 1099511627776 < ((-1392743991335 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 475503930912343517077961088037073414095811530944863977532857956972867939779771470897656448659711126668151301992335070841914928029366227949550893278671142237953751030693887 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082E2AtanPositive.hi)) = N3.frac (-1392743991335) 1099511627776 := root129_rdn_cert (-1392743991335 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082E2AtanPositive.lo) = N3.frac (-2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1392743991333 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1324454724720956325974086330283615428429532339712117588336026150391937089063105088486338718242061331896249284226891661050047419525774238403366046596156248037969092142956543 rfl
  have hInt19 : (-2279953273943188223663956317823925420454607189175357467183825061605693163361872973757333841455865750233483744812252161726154440702907941848543629807677068665564936738484931 : Int) * 1099511627776 ≤ (-1392743991333 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 475470567426037210826989474081609227473771382993080817941743132761021246618640093700146893437874614867199088411364483952518392499487083985393517921219751962030907857043456 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082E2AtanPositive.lo)) = N3.frac (-1392743991333) 1099511627776 := root129_rup_cert (-1392743991333 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082E2AtanValue.lo = N3.frac (-1392743991335) (1099511627776) := by simp only [q11EdgeS005G028082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082E2AtanValue.hi = N3.frac (-1392743991333) (1099511627776) := by simp only [q11EdgeS005G028082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1392743991335 : Int) * 1099511627776 = (-1392743991335 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082E2AtanPositive.hi)) = q11EdgeS005G028082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1392743991333 : Int) * 1099511627776 = (-1392743991333 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082E2AtanPositive.lo)) = q11EdgeS005G028082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082E2 : EV := ⟨⟨((-60787121661 : Rat) / 274877906944), ((-15196780415 : Rat) / 68719476736)⟩, ⟨((196746948489 : Rat) / 274877906944), ((786987793957 : Rat) / 1099511627776)⟩, ⟨((-1392743991335 : Rat) / 1099511627776), ((-1392743991333 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082E2AtU_exact : edge q11EdgeS005G028082E2U q11EdgeS005G028082Y = q11EdgeS005G028082E2 := by
  refine q11Edge082_exact q11EdgeS005G028082E2U q11EdgeS005G028082Y q11EdgeS005G028082E2LogArgument q11EdgeS005G028082E2AtanArgument q11EdgeS005G028082E2LogValue q11EdgeS005G028082E2AtanValue q11EdgeS005G028082E2
    q11EdgeS005G028082E2LogArgument_exact q11EdgeS005G028082E2AtanArgument_exact q11EdgeS005G028082E2LogValue_exact q11EdgeS005G028082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E2U = N3.frac (-31452161881164754784911) (16113808892737770805000) := by simp only [q11EdgeS005G028082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (16113808892737770805000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-31452161881164754784911 : Int) * 1 < (0 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082E2LogValue.lo = N3.frac (196746948489) (137438953472) := by simp only [q11EdgeS005G028082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082E2LogValue.hi = N3.frac (786987793957) (549755813888) := by simp only [q11EdgeS005G028082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (196746948489 : Int) * (274877906944 : Int) = (196746948489 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.lo) = N3.frac (196746948489) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (786987793957 : Int) * (1099511627776 : Int) = (786987793957 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.hi) = N3.frac (786987793957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082E2AtanValue.lo = N3.frac (-1392743991335) (1099511627776) := by simp only [q11EdgeS005G028082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082E2AtanValue.hi = N3.frac (-1392743991333) (1099511627776) := by simp only [q11EdgeS005G028082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((786987793957 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-312523833819 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.hi) - (1 : Rat)) = N3.frac (-312523833819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-31452161881164754784911 : Int) * (-312523833819 : Int) * (17717320245325490562923159879680000 : Int) = (9829550212997420250559410452705109 : Int) * 16113808892737770805000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.hi) - (1 : Rat))) = N3.frac (9829550212997420250559410452705109) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-1392743991335 : Int) * (55366625766642158009134874624 : Int) = (-42961245185391314349993359375 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082E2AtanValue.lo) = N3.frac (-42961245185391314349993359375) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((9829550212997420250559410452705109 : Int) * 55366625766642158009134874624 + (-42961245185391314349993359375 : Int) * 17717320245325490562923159879680000) * (17717320245325490562923159879680000 : Int) = (-3918048246327800341438464547294891 : Int) * 17717320245325490562923159879680000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E2AtanValue.lo)) = N3.frac (-3918048246327800341438464547294891) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((196746948489 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-78130958455 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.lo) - (1 : Rat)) = N3.frac (-78130958455) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (885866012266274528146157993984000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-31452161881164754784911 : Int) * (-78130958455 : Int) * (885866012266274528146157993984000 : Int) = (491477510651443620622028760374501 : Int) * 16113808892737770805000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.lo) - (1 : Rat))) = N3.frac (491477510651443620622028760374501) (885866012266274528146157993984000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-1392743991333 : Int) * (55366625766642158009134874624 : Int) = (-42961245185329621396438828125 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082E2AtanValue.hi) = N3.frac (-42961245185329621396438828125) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (885866012266274528146157993984000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (885866012266274528146157993984000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((491477510651443620622028760374501 : Int) * 55366625766642158009134874624 + (-42961245185329621396438828125 : Int) * 885866012266274528146157993984000) * (885866012266274528146157993984000 : Int) = (-195902412313830321720992489625499 : Int) * 885866012266274528146157993984000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E2AtanValue.hi)) = N3.frac (-195902412313830321720992489625499) (885866012266274528146157993984000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17717320245325490562923159879680000 : Nat) := by decide +kernel
  have hInt79 : (-243148486644 : Int) * 17717320245325490562923159879680000 ≤ (-3918048246327800341438464547294891 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3918048246327800341438464547294891 : Int) * 1099511627776 < ((-243148486644 : Int)+1) * 17717320245325490562923159879680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E2AtanValue.lo))) = N3.frac (-243148486644) 1099511627776 := root129_rdn_cert (-243148486644 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (885866012266274528146157993984000 : Nat) := by decide +kernel
  have hInt83 : ((-243148486640 : Int)-1) * 885866012266274528146157993984000 < (-195902412313830321720992489625499 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-195902412313830321720992489625499 : Int) * 1099511627776 ≤ (-243148486640 : Int) * 885866012266274528146157993984000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E2AtanValue.hi))) = N3.frac (-243148486640) 1099511627776 := root129_rup_cert (-243148486640 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082E2.g.lo = N3.frac (-60787121661) (274877906944) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-243148486644 : Int) * 274877906944 = (-60787121661 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E2AtanValue.lo))) = q11EdgeS005G028082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082E2.g.hi = N3.frac (-15196780415) (68719476736) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-243148486640 : Int) * 68719476736 = (-15196780415 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E2AtanValue.hi))) = q11EdgeS005G028082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082E2.l.lo = N3.frac (196746948489) (274877906944) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (196746948489 : Int) * 274877906944 = (196746948489 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.lo) = q11EdgeS005G028082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082E2.l.hi = N3.frac (786987793957) (1099511627776) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (786987793957 : Int) * 1099511627776 = (786987793957 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E2LogValue.hi) = q11EdgeS005G028082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082E2.a.lo = N3.frac (-1392743991335) (1099511627776) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1392743991335 : Int) * 1099511627776 = (-1392743991335 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082E2AtanValue.lo = q11EdgeS005G028082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082E2.a.hi = N3.frac (-1392743991333) (1099511627776) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1392743991333 : Int) * 1099511627776 = (-1392743991333 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082E2AtanValue.hi = q11EdgeS005G028082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082E2_exact : edge (q11EdgeS005G028082X - 2) q11EdgeS005G028082Y = q11EdgeS005G028082E2 := by
  rw [q11EdgeS005G028082E2U_exact]
  exact q11EdgeS005G028082E2AtU_exact

end Li2Lean.P0.Q11Data
end
